'use strict';
// CLI only. Public callable kernels still support arbitrary precision retries.
// Use a small CLI for a single total kernel over bounded nonnegative arguments
// or a read-only byte string. The ordinary emitter handles every other case.
const R=require('./engine'), fast=require('./fast');
const decimal=String.raw`
static bool parse(const char *p, int64_t &out, bool &invalid) {
    const bool minus = *p == '-';
    if (minus || *p == '+') ++p;
    if (!*p) return false;
    uint64_t n = 0;
    for (; *p; ++p) {
        const unsigned d = unsigned(*p - '0');
        if (d > 9) return false;
        if (n > (uint64_t(INT64_MAX)-d)/10) invalid = true;
        else n = 10*n+d;
    }
    if (minus && n) invalid = true;
    out = int64_t(n);
    return true;
}`;
function expression(e){
  if(!e||e.flow||e.num||e.wraps||e.within||e.check)return false;
  if(e.k==='call'&&['min','max','len'].includes(e.name))return e.args.every(expression);
  if(e.k==='num'||e.k==='name')return true;
  return ['binary','logic'].includes(e.k)&&expression(e.a)&&expression(e.b);
}
function scalar(body){
  return body.every(s=>{
    if(s.k!=='for'&&!expression(s.e))return false;
    if(s.k==='if')return scalar(s.yes)&&scalar(s.no);
    if(['while','for'].includes(s.k))return scalar(s.body);
    return ['var','let','set','return'].includes(s.k)&&!s.act;
  });
}
module.exports=function standalone(src,linux=false,runtimeFirst=false){
  let fs;
  try{fs=fast.withContracts(R.take(src))}catch(e){if(e?.diagnostic)return null;throw e}
  if(linux&&runtimeFirst){
    if(fs.length===1&&fs[0].usesFinite){
      const finite=require('./finite-cli')(fs[0],direct,decimal);
      if(finite)return finite;
    }
    const row=require('./row-dp')(fs,direct);
    if(row)return row;
  }
  const capture=require('./static-output');
  const output=capture(fs)||capture.family(fs);
  if(output){
    const {frozen,data,axes,pointer='answer',size='sizeof(answer)-1'}=output;
    const ranges=axes||output.args.map(v=>[v,v]);
    let read='',stride=1n;
    const terms=[];
    if(ranges.length){
      read='    bool invalid = false;\n';
      for(const [i,[lo,hi]] of ranges.entries()){
        const a='a'+i;
        read+='    int64_t '+a+'; if (!parse(argv['+(i+1)+'], '+a+', invalid)) return error("NumberFormatError");\n';
        read+='    invalid |= '+(lo===hi?a+' != '+lo+'LL':a+' < '+lo+'LL || '+a+' > '+hi+'LL')+';\n';
        if(lo!==hi)terms.push('('+a+'-'+lo+'LL)*'+stride);
        stride*=hi-lo+1n;
      }
      read+='    if (invalid) return error("InvalidError");\n';
      if(axes)read+='    const unsigned row = '+terms.join('+')+';\n';
    }
    const kernel=(ranges.length?decimal+'\n':'')+data;
    if(linux)return {...direct(kernel,ranges.length+1,'\n'+read+
      '    return send_bytes(1,'+pointer+','+size+') ? 0 : error("WriteError");'),frozen};
    return {ok:true,fast:true,standalone:true,service:false,parallel:false,frozen,code:String.raw`
#include <stdio.h>
#include <stdint.h>
${kernel}
static int error(const char *s){fprintf(stderr,"%s\n",s);return 1;}
int main(int argc,char **argv){
    if(argc!=${ranges.length+1})return error("ArityError");
    (void)argv;
${read}    if(fwrite(${pointer},1,${size},stdout)!=${size} || fflush(stdout))
        return error("WriteError");
    return 0;
}
`};
  }
  const frozen=require('./freeze').closed(fs);
  if(frozen){
    const bytes='static constexpr char answer[] = "' + frozen.value + '\\n";';
    if(linux)return {...direct('',1,`
    ${bytes}
    return send_bytes(1,answer,sizeof(answer)-1) ? 0 : error("WriteError");`),frozen};
    return {ok:true,fast:true,standalone:true,service:false,parallel:false,frozen,code:String.raw`
#include <stdio.h>
int main(int argc,char **) {
    if(argc!=1){fputs("ArityError\n",stderr);return 1;}
    ${bytes}
    if(fwrite(answer,1,sizeof(answer)-1,stdout)!=sizeof(answer)-1 || fflush(stdout)){
        fputs("WriteError\n",stderr);return 1;
    }
    return 0;
}
`};
  }
  const reduced=capture.reduceCalls(fs);
  if(reduced)fs=reduced.functions;
  const f=fs.at(-1);
  if(f.service||f.unit||f.maybe||f.fields||f.deep||f.externalIO||
     f.nonzero||f.num||f.mode!=='finite'||f.resources?.groups||f.declaration!=='int'||f.requires.length||
     f.when||f.assertions.length||!f.params.length)return null;
  const text=f.params.length===1&&f.params[0].type==='text'&&!f.params[0].exact&&!f.params[0].changed;
  if(!text&&!f.params.every(p=>p.type==='int'&&!p.num&&p.domain&&
     p.domain[0]>=0n&&p.domain[1]<=9223372036854775807n))return null;
  const jump={};
  let code=fs.length===1&&scalar(f.body)?fast(fs,'raptor_run',true,null,jump):
    require('./orbit').compile(fs,'raptor_run',null,jump)||fast.jumpCli(fs,'raptor_run',jump);
  // A range sum may have erased the loop before code generation. Its
  // expanded intermediates can exceed a word even when the polynomial
  // jump proves that the answer fits. Retry the checked source loop only
  // if these forms still refer to the same entry and its input contract.
  if(!code&&f.rangeSum&&!reduced){
    try{
      const original=fast.withContracts(R.compile(src,{optimize:false}));
      code=fast.jumpCli(original,'raptor_run',jump);
    }catch(e){
      // A large constant range can require folding just to be admitted.
      if(!e?.diagnostic)throw e;
    }
  }
  const symbolic=jump.kind?{symbolic:jump}:{};
  if(!code)return text&&fs.length===1&&scalar(f.body)?widePosition(f,linux):null;
  const args=text?['reinterpret_cast<const uint8_t*>(argv[1])','int64_t(n)']:f.params.map((_,i)=>'a'+i);
  const read=text?`const size_t n = strlen(argv[1]);
    if (n > INT32_MAX) return error("HostLimitError");`:args.map((a,i)=>
      'int64_t '+a+'; if (!parse(argv['+(i+1)+'], '+a+', invalid)) return error("NumberFormatError");').join('\n    ');
  // Use the same parser and argument checks for either runtime. In particular,
  // malformed numbers take precedence over earlier out-of-domain values.
  if(linux && !code.includes('std::')){
    const kernel=code.replace(/^#include <(algorithm|vector|memory|utility)>$/gm,'');
    const target=direct(text?kernel:kernel+decimal, f.params.length+1, `
    ${text?linuxText:'bool invalid = false;\n    '+read}
    int64_t result;
    if (${text?'':'invalid || '}!raptor_run_try(${args.join(', ')}, &result)) return error("InvalidError");
    // Negate in unsigned arithmetic so INT64_MIN also works.
    const auto bits=uint64_t(result);
    return decimal_line(result<0 ? uint64_t(0)-bits : bits, result<0);`);
    if(reduced)target.frozen=reduced.frozen;
    return Object.assign(target,symbolic);
  }
  return {ok:true,...symbolic,...(reduced?{frozen:reduced.frozen}:{}),fast:true,standalone:true,service:false,parallel:false,code:String.raw`
#include <stdio.h>
#include <string.h>
${code}
${text?'':decimal}
static int error(const char *message) {
    fprintf(stderr, "%s\n", message);
    return 1;
}
__attribute__((hot)) int main(int argc, char **argv) {
    if (argc != ${f.params.length+1}) return error("ArityError");
    bool invalid = false;
    ${read}
    int64_t result;
    if (invalid || !raptor_run_try(${args.join(', ')}, &result)) return error("InvalidError");
    if (printf("%lld\n", (long long)result) < 0 || fflush(stdout)) return error("WriteError");
    return 0;
}
`};
};

// For n <= INT32_MAX, 255*n*(n+1)/2 < 2^69. Keep the ordinary
// callable ABI unchanged and format the full nonnegative answer here.
function widePosition(f,linux){
  const env=new Map([[f.params[0].name,{id:'data',size:{id:'length'},type:'uint8_t'}]]);
  const body=[];
  if(!require('./moments')(f,env,s=>body.push(s),true,true))return null;
  if(linux)return direct('',2,`
    ${linuxText}
    const int64_t length=int64_t(n);
    const uint8_t *data=reinterpret_cast<const uint8_t*>(argv[1]);
    ${body.join('\n    ')}
    return decimal_line(foldResult,false);`);
  return {ok:true,fast:true,standalone:true,service:false,parallel:false,code:String.raw`
#include <stdio.h>
#include <stdint.h>
#include <string.h>
static int error(const char *message) {
    fprintf(stderr,"%s\n",message);
    return 1;
}
int main(int argc,char **argv) {
    if (argc!=2) return error("ArityError");
    const size_t n=strlen(argv[1]);
    if (n>INT32_MAX) return error("HostLimitError");
    const int64_t length=int64_t(n);
    const uint8_t *data=reinterpret_cast<const uint8_t*>(argv[1]);
    ${body.join('\n    ')}
    char buf[40];
    char *end=buf+sizeof(buf), *p=end;
    *--p='\n';
    do {
        *--p=char('0'+foldResult%10);
        foldResult/=10;
    } while (foldResult);
    if (fwrite(p,1,end-p,stdout)!=size_t(end-p) || fflush(stdout)) return error("WriteError");
    return 0;
}
`};
}

const linuxText=`const size_t n=byte_length(argv[1]);
    if (n>INT32_MAX) return error("HostLimitError");`;

function direct(kernel,argc,body){
  const runtime=require('fs').readFileSync(__dirname+'/linux_cli.h','utf8');
  return {ok:true,fast:true,standalone:true,service:false,parallel:false,
    linuxCLI:true,code:`${runtime}
${kernel}
extern "C" __attribute__((used)) int raptor_main(long argc, char **argv) {
    if (argc!=${argc}) return error("ArityError");${body}
}
`};
}
