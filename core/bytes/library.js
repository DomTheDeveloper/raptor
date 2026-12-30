'use strict';
// Compile a local library of independent certified text reductions. C ABI
// scan_NAME(slice, size) -> u64. UINT64_MAX is outside the admitted results.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const crypto=require('node:crypto'),{execFileSync}=require('node:child_process');
const lower=require('./emit');
const digest=x=>crypto.createHash('sha256').update(x).digest('hex');
function compile(inputs,target,output,cache,session) {
  if(!['native','wasm'].includes(target)||!inputs.length)throw Error('expected native or wasm and input files');
  const unique=new Set(),reports=[],units=[],assembly=[], tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-lib-'));
  try {
    const cc=target==='wasm'?'clang':'gcc';
    const opts=target==='wasm'?['--target=wasm32','-ffreestanding','-nostdlib']:['-march=native','-fPIC'];
    const avx2=target==='native' && process.env.RAPTOR_AVX2!=='0';
    if(avx2)opts.push('-DRAPTOR_AVX2=1');
    const version=session?.version||execFileSync(cc,['--version'],{encoding:'utf8'}).split('\n')[0];
    const features=session?.features||(target==='wasm'?'wasm32':execFileSync(cc,['-march=native','-dM','-E','-'],{input:'',encoding:'utf8'}));
    if(session)Object.assign(session,{version,features});
    if(cache)fs.mkdirSync(cache,{recursive:true});
    for(const file of inputs){
      const src=fs.readFileSync(file,'utf8');
      if(path.resolve(file)===path.resolve(output))throw Error('Output must be distinct from source');
      const known=session?.compiled.get(file);
      const item=known?.src===src?known:{src,...lower(src,'raptor_checked')};
      session?.compiled.set(file,item);
      const {code,report,params}=item;
      const name='scan_'+report.function;
      if(!/^scan_[a-zA-Z_][a-zA-Z_0-9]*$/.test(name)||unique.has(name))throw Error('invalid or duplicate export '+name);
      unique.add(name);
      const unit=code.replace('bool raptor_checked(', 'static inline bool raptor_checked(')+
        '\nuint64_t '+name+'(const uint8_t *data, size_t length){\n'+
        '    uint64_t result; return raptor_checked(data,length,&result) ? result : UINT64_MAX;\n}\n';
      units.push(unit);
      assembly.push(require('./x86')(name,report.classifier,params,features.includes('__AVX512VBMI__')));
      reports.push({name,source:digest(src),algorithm:report.classifier,admittedBytes:report.admittedBytes});
    }
    // Batch cold builds. A persistent object cache trades cold throughput for
    // rebuilding just the changed functions on subsequent edits.
    const fast=target==='native'&&process.platform==='linux'&&process.arch==='x64'&&
      ['AVX512F','AVX512BW','POPCNT'].every(x=>features.includes('__'+x+'__'))&&assembly.every(Boolean);
    const fingerprint=session&&digest(JSON.stringify([target,fast,avx2,reports]));
    if(session&&session.last===fingerprint&&fs.existsSync(output)&&digest(fs.readFileSync(output))===session.report.sha256)
      return {...session.report,unchanged:true};
    const objects=[], flags=fast?[]:['-std=c11','-O3',...opts];
    function object(source,id){
      const key=digest(JSON.stringify([version,features,flags,source]));
      const dest=path.join(tmp,id+'.o');
      const cached=cache&&path.join(cache,key+'.o');
      if(cached&&fs.existsSync(cached)){
        fs.copyFileSync(cached,dest);
        reports[id].reused=true;
      }else{
        execFileSync(cc,[...flags,'-c','-x',fast?'assembler':'c','-','-o',dest],{input:source,stdio:['pipe','inherit','inherit']});
        if(cached){
          const staged=cached+'.'+process.pid;
          fs.copyFileSync(dest,staged);
          fs.renameSync(staged,cached);
        }
      }
      objects.push(dest);
    }
    if(cache)(fast?assembly:units).forEach(object);
    else if(fast){
      // No C preprocessing or CRT required. Keep the object cache path
      // unchanged and assemble each fresh bundle in a single invocation.
      const dest=path.join(tmp,'all.o');
      execFileSync('as',['--64','-o',dest,'-'],{
        input:assembly.join('\n'),stdio:['pipe','inherit','inherit']
      });
      objects.push(dest);
    }
    else object(units.map((s,i)=>s.replaceAll('raptor_checked','raptor_checked_'+i)).join('\n'),0);
    const link=target==='wasm'?['-Wl,--no-entry','-Wl,--export-memory',...Array.from(unique,n=>'-Wl,--export='+n)]:fast?['-shared','-nostdlib','-Wl,-z,noseparate-code']:['-shared'];
    const stage=fs.mkdtempSync(path.join(path.dirname(output),'.raptor-'));
    try{
      const artifact=path.join(stage,'output');
      if(fast&&!cache){
        execFileSync('ld',['-shared','--build-id','-z','noseparate-code','-z','noexecstack',
          ...objects,'-o',artifact],{stdio:['ignore','inherit','inherit']});
      }else execFileSync(cc,[...opts,...link,...objects,'-o',artifact],{stdio:['ignore','inherit','inherit']});
      fs.renameSync(artifact,output);
    }finally{fs.rmSync(stage,{recursive:true,force:true});}
    const report={target,backend:fast?'avx512':'c',compiler:version,sha256:digest(fs.readFileSync(output)),exports:reports};
    if(session)Object.assign(session,{last:fingerprint,report});
    return report;
  } finally {fs.rmSync(tmp,{recursive:true,force:true});}
}
module.exports=compile;
if(require.main===module)try{
  const [target,output,cache,mode,...files]=process.argv.slice(2);
  if(mode==='watch'){
    const session={compiled:new Map()};
    const build=()=>{
      try{console.log(JSON.stringify(compile(files,target,output,cache,session)));}
      catch(e){console.log(JSON.stringify({error:e.message}));}
    };
    build();
    require('node:readline').createInterface({input:process.stdin}).on('line',build);
  }else console.log(JSON.stringify(compile(files,target,output,cache),null,2));
}catch(e){console.error(e.message);process.exitCode=1;}
