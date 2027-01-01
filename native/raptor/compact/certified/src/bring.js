'use strict';
/* from "limits.rs" import MAX_LEN, SEED as seed

   Read integer constants out of a Rust file and write them into that line, as
   from rust import const MAX_LEN: u32 = 4096. The compiler then sees one source
   text that depends on no other file. A constant keeps its Rust type, so it wraps
   unless the import says clamp, unlim or fit. Only whole constants are read: a value that this cannot
   work out, or a name that the file defines twice, is an error and never a guess. */
const fs=require('node:fs'),path=require('node:path'),Num=require('./numbers.js');
const refuse=(line,message)=>{throw {diagnostic:true,ok:false,code:'Import',line,message}};
// Blank out comments, strings and characters.
function code(s){
 let out='',i=0;
 while(i<s.length){
  let m;const rest=s.slice(i,i+400);
  if(rest.startsWith('//')){while(i<s.length&&s[i]!=='\n')i++;continue}
  if(rest.startsWith('/*')){let depth=0;do{if(s.startsWith('/*',i)){depth++;i+=2}else if(s.startsWith('*/',i)){depth--;i+=2}else i++}while(depth&&i<s.length);out+=' ';continue}
  if((m=/^b?r(#*)"/.exec(rest))&&!/\w$/.test(out)){const end=s.indexOf('"'+m[1],i+m[0].length);i=end<0?s.length:end+1+m[1].length;out+='""';continue}
  if(s[i]==='"'){i++;while(i<s.length&&s[i]!=='"')i+=s[i]==='\\'?2:1;i++;out+='""';continue}
  if(m=/^'(?:\\(?:u\{[^}]*\}|x..|.)|[^\\'])'/u.exec(rest)){i+=m[0].length;out+="' '";continue}
  out+=s[i++];
 }
 return out;
}
function constants(text,file,line){
 const all=new Map(),done=new Map();
 for(const m of code(text).matchAll(/\bconst\s+([A-Za-z_]\w*)\s*:\s*([iu](?:8|16|32|64|128|size))\s*=\s*([^;]*);/g))
  all.set(m[1],[...all.get(m[1])||[],{type:m[2],text:m[3].trim()}]);
 function get(name,trail=[]){
  if(done.has(name))return done.get(name);
  const found=all.get(name);
  if(!found)refuse(line,'No integer constant '+name+' in '+file+'.');
  if(found.length>1)refuse(line,file+' defines '+name+' more than once.');
  if(trail.includes(name))refuse(line,name+' in '+file+' depends on itself.');
  const [{type,text}]=found,value=work(name,type,text,[...trail,name]),out={type,value};done.set(name,out);return out;
 }
 // An expression of one Rust type. Rust itself refuses a constant that overflows.
 function work(name,type,text,trail){
  const unknown=()=>refuse(line,'The value of '+name+' in '+file+' is more than plain integer arithmetic: '+text.slice(0,60)+'.');
  const tok=text.match(/0[xob][0-9a-fA-F_]+(?:[iu](?:8|16|32|64|128|size))?|\d[\d_]*(?:[iu](?:8|16|32|64|128|size))?(?![.\w])|[A-Za-z_]\w*(?:::\w+)*|<<|>>|[-+*/%&|^!()]|\S/g)||[];let at=0;
  const fits=(v,t)=>{const [lo,hi]=Num.range(t);if(v<lo||v>hi)refuse(line,name+' in '+file+' does not fit '+t+'.');return v};
  const turn=(v,t)=>{const [lo,hi]=Num.range(t),m=hi-lo+1n;return ((v-lo)%m+m)%m+lo};
  const levels=[['|'],['^'],['&'],['<<','>>'],['+','-'],['*','/','%']];
  function unary(t){
   const x=tok[at++];if(x===undefined)unknown();
   if(x==='-'){   // -128 is one number, though 128 alone is no i8
    if(/^\d/.test(tok[at]||''))return fits(-literal(tok[at++],t),t);
    return fits(-unary(t),t);
   }
   if(x==='!'){const v=unary(t);return t[0]==='u'?Num.range(t)[1]-v:-1n-v}
   if(x==='('){const v=binary(0,t);if(tok[at++]!==')')unknown();return v}
   if(/^\d/.test(x))return fits(literal(x,t),t);
   const m=/^([iu]\w+)::(MAX|MIN|BITS)$/.exec(x);
   if(m&&Num.scalar.test(m[1])&&m[2]!=='BITS'){if(m[1]!==t)unknown();return Num.range(t)[m[2]==='MAX'?1:0]}
   if(/^(?:Self::)?[A-Z_a-z]\w*$/.test(x)&&tok[at]!=='('){const c=get(x.replace('Self::',''),trail);if(c.type!==t)unknown();return c.value}
   unknown();
  }
  function literal(x,t){
   const m=/^(0[xob][0-9a-fA-F_]+?|[\d_]+)([iu](?:8|16|32|64|128|size))?$/.exec(x);if(!m||m[2]&&m[2]!==t)unknown();
   try{return BigInt(m[1].replaceAll('_',''))}catch{unknown()}
  }
  function binary(level,t){
   if(level===levels.length)return unary(t);
   let a=binary(level+1,t);
   while(levels[level].includes(tok[at])){
    const op=tok[at++];
    // The count of a shift may have a type of its own, as in 1 << 3u32.
    if(op==='<<'||op==='>>'){
     const own=/^\d.*?([iu]\w+)$/.exec(tok[at]||''),n=own?literal(tok[at++],own[1]):binary(level+1,t),bits=t.endsWith('size')?64n:BigInt(t.slice(1));if(n<0n||n>=bits)unknown();
     a=op==='<<'?turn(a<<n,t):a>>n;continue;
    }
    const b=binary(level+1,t);
    if('/%'.includes(op)&&!b)unknown();
    a=fits(op==='+'?a+b:op==='-'?a-b:op==='*'?a*b:op==='/'?a/b:op==='%'?a%b:op==='&'?a&b:op==='|'?a|b:a^b,t);
   }
   return a;
  }
  // (…) as u32 around the whole value, or a constant of another type before as.
  const cast=/^([A-Z_a-z]\w*)\s+as\s+([iu]\w+)$/.exec(text);
  if(cast&&cast[2]===type&&all.has(cast[1]))return turn(get(cast[1],trail).value,type);
  const v=binary(0,type);if(at!==tok.length)unknown();return v;
 }
 return get;
}
function bring(source,file){
 if(!/^from *"/m.test(source))return source;
 return source.split('\n').map((s,i)=>{
  const m=/^from *"([^"]*)" *import +(.*?)\s*(?:#.*)?\r?$/.exec(s),line=i+1;if(!m)return s;
  if(!m[1].endsWith('.rs'))refuse(line,'Import constants from a Rust file, such as "limits.rs".');
  let text;try{text=fs.readFileSync(path.resolve(path.dirname(file),m[1]),'utf8')}catch{refuse(line,'Cannot read '+m[1]+'.')}
  const get=constants(text,m[1],line);
  return 'from rust import '+m[2].split(',').map(x=>{
   const p=/^\s*(?:(wrap|clamp|unlim|fit)\s+)?([A-Za-z_]\w*)(?:\s+as\s+([A-Za-z_]\w*))?\s*$/.exec(x);if(!p)refuse(line,'Name the constants, as in from "limits.rs" import MAX_LEN, SEED as seed.');
   const {type,value}=get(p[2]);return (p[1]?p[1]+' ':'')+'const '+(p[3]||p[2])+': '+type+' = '+value;
  }).join(', ');
 }).join('\n');
}
module.exports=bring;
