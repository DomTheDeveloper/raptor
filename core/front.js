'use strict';
const plugins=require('../certified/src/plugins.js');
plugins.commandLine();
const fs=require("fs"),general=require("../certified/src/errors.js");
function probe(s) {
    // Alternate frontends do not participate in compiler plugin checks.
    if(plugins.names().length)return {g:general.check(s),bytes:null,i:null,imageError:'Requires the stock compiler.'};
    const g=general.check(s),i=require('./image/emit.js').compile(s.replace(/^(halt|mayhalt) +(?=def\b)/gm,''),{name:"raptor_image"});
    let bytes=null;
    if(s.includes('text'))try {bytes=require('./bytes/emit.js')(s,'raptor_bytes')}catch{}
    return {g,bytes,i:i.ok ? i.certificate:null,imageError:i.ok?null:i.message,imageCode:i.ok ? i.code:null};
}
function plan(s,input) {
    if(input.cache) return require('../certified/src/engine.js').withStageCache(input.cache,()=>makePlan(s,input));
    return makePlan(s,input);
}
function makePlan(s,input) {
    const p=probe(s);
    if (p.bytes && input.mode==='direct' && process.platform==='linux' && process.arch==='x64'){
        const flags=fs.readFileSync('/proc/cpuinfo','utf8').match(/^flags\s*:\s*(.*)$/m);
        p.bytes.cli=require('./bytes/cli')(p.bytes,flags?flags[1].split(' '):[]);
    }
    if (!p.g.ok || p.bytes) return p;
    // Preserve the source ABI before optimization consumes the checked AST.
    // argv alone cannot distinguish a byte sequence from a list of integers.
    p.parameters=require('../certified/src/engine.js').look(s).at(-1).params.map(x=>x.type);
    // Only the original determines admission. A refused rewrite falls back
    // to that same checked source, with no rewrite steps in the certificate.
    const alt=input.candidate;
    p.rewritten=alt!==undefined && general.check(alt).ok;
    p.native=native(p.rewritten ? alt : s,input.mode);
    return p;
}
function native(s,mode) {
    return require('../certified/src/standalone.js')(s,(mode==='auto' || mode==='direct') && process.platform==='linux' && process.arch==='x64')||require('../certified/src/emit.js')(s);
}
function emit(s,mode) {
    const g=general.check(s);
    if(!g.ok)return {g};
    return {g,native:native(s,mode)};
}
// What build prints about the program: how long it can take and how much memory it needs.
function proved(s) {
    const C=require('../certified/src/cost.js'),R=require('../certified/src/engine.js');
    return C.proved(s,R.compile(s).at(-1).name).flatMap(p=>C.spoken(p).map(x=>x.replace(/ {2,}/,': ')+(p.when==='always'?'':', when '+p.when)));
}
function respond(input) {
    const {mode,src}=input;
    if (mode==='certify') return JSON.stringify(general.certify(src,{scalar:true}));
    const out=input.plan?plan(src,input):mode==='proved'?proved(src):mode==='scalar'?{g:general.check(src)}:mode==='probe'?probe(src):emit(src,mode);
    return JSON.stringify(out,(_,v)=>typeof v==='bigint'?String(v):v);
}
if(process.argv[2]==='--watch'){
    require('node:readline').createInterface({input:process.stdin}).on('line',line=>{
        try { process.stdout.write(respond(JSON.parse(line))+'\n'); }
        catch(e) { process.stdout.write(JSON.stringify({failure:String(e.message||e)})+'\n'); }
    });
}else process.stdout.write(respond(JSON.parse(fs.readFileSync(0,'utf8'))));
