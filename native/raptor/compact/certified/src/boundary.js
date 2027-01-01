/* Source-visible input adapters for Raptor. The VM supplies checked argument types.
   This module never opens a file. Only a host grant can satisfy a file read. */
const Boundary=(()=>{
'use strict';
const maxBytes=4096;
const maxShift=65536n;
const messages=Object.freeze({
 FileNotFoundError:'No granted file has that name.',
 PermissionDeniedError:'The host denied the read.',
 IOError:'The host could not complete the file read.',
 TimeoutError:'The host reported a read timeout.',
 FileTooLargeError:'The input file exceeds 4096 bytes.',
 EmptyFileError:'The input contains no integer.',
 EncodingError:'Supply valid UTF-8 bytes.',
 NumberFormatError:'Expected a number in the supported decimal syntax.',
 InvalidRecordError:'Record indices start at zero.',
 EndOfFileError:'The requested record is past the end.',
 TruncatedRecordError:'The final record needs a line terminator.',
 NaNError:'NaN is not a real number.',
 InfinityError:'Infinity cannot be converted to an integer.',
 FloatOverflowError:'The magnitude overflows finite binary64.',
 FloatUnderflowError:'A nonzero quantity became zero or subnormal in binary64.',
 InexactIntegerError:'The truncated binary64 value lies outside the safe integer range.',
 NegativeRootError:'The real square root requires a nonnegative operand.',
 DivideByZeroError:'The denominator is positive or negative zero.',
 NegativeSizeError:'Size and capacity must both be nonnegative.',
 SizeLimitError:'The request exceeds the stated capacity.',
 NegativeShiftError:'A left shift requires a nonnegative count.',
 ShiftLimitError:'The shift exceeds the per-operation budget or host limit.'
});
const ops=Object.create(null);
function declare(name,args,errors,io=false){
 ops[name]=Object.freeze({args:Object.freeze(args),errors:Object.freeze(errors),io});
}
const fileErrors=['FileNotFoundError','PermissionDeniedError','IOError','TimeoutError',
 'FileTooLargeError','EmptyFileError','EncodingError','NumberFormatError'];
declare('read_file',['text'],fileErrors.filter(t=>!['EmptyFileError','NumberFormatError'].includes(t)),true);
declare('read_int_file',['text'],fileErrors,true);
declare('read_int_record',['text','int'],[...fileErrors,'InvalidRecordError','EndOfFileError','TruncatedRecordError'],true);
const floats=['EncodingError','NumberFormatError','NaNError','InfinityError',
 'FloatOverflowError','FloatUnderflowError','InexactIntegerError'];
declare('float_to_int',['text'],floats);
declare('sqrt_to_int',['text'],[...floats,'NegativeRootError']);
declare('quotient_to_int',['text','text'],[...floats,'DivideByZeroError']);
declare('checked_size',['int','int'],['NegativeSizeError','SizeLimitError']);
declare('shift_left',['int','int'],['NegativeShiftError','ShiftLimitError']);
Object.freeze(ops);
const ok=value=>({ok:true,value});
const bad=(code,line)=>({ok:false,code,line,message:messages[code]});
function decode(bytes,line){
 try {
  // A BOM is input, so a BOM-prefixed numeral cannot silently become a valid integer.
  return ok(new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes));
 }catch{return bad('EncodingError',line)}
}
function fromHost(code,line){
 switch(code){
  case 'ENOENT':case 'ENOTDIR':return bad('FileNotFoundError',line);
  case 'EACCES':case 'EPERM':return bad('PermissionDeniedError',line);
  case 'ETIMEDOUT':return bad('TimeoutError',line);
  case 'EFBIG':return bad('FileTooLargeError',line);
  default:return bad('IOError',line);
 }
}
function read(name,line,opts){
 const key=decode(name,line);
 if(!key.ok)return key;
 try{
  let bytes;
  if(opts.files instanceof Map&&opts.files.has(key.value)){
   bytes=opts.files.get(key.value);
   if(bytes&&typeof bytes.error==='string')return fromHost(bytes.error,line);
   if(typeof bytes==='string'){
    if(bytes.length>maxBytes)return bad('FileTooLargeError',line);
    bytes=new TextEncoder().encode(bytes);
   }else if(Array.isArray(bytes)){
    if(bytes.length>maxBytes)return bad('FileTooLargeError',line);
    for(const x of bytes)if(!Number.isInteger(x)||x<0||x>255)return bad('IOError',line);
    bytes=Uint8Array.from(bytes);
   }
  }else if(typeof opts.loadFile==='function'){
   bytes=opts.loadFile(key.value,maxBytes);
  }else return bad('FileNotFoundError',line);
  if(!(bytes instanceof Uint8Array))return bad('IOError',line);
  if(bytes.length>maxBytes)return bad('FileTooLargeError',line);

  return decode(bytes,line);
 }catch(e){
  try{return fromHost(e?.code,line)}catch{return bad('IOError',line)}
 }
}
function integerFile(xs,line,opts){
 const [name,index]=xs;
 if(index!==undefined&&index<0n)return bad('InvalidRecordError',line);
 const data=read(name,line,opts);
 if(!data.ok)return data;
 let text=data.value;
 if(index===undefined)text=text.replace(/\r?\n$/,'');
 else{
  // Delimited records use a mandatory final LF (or CRLF) to detect a short write.
  const parts=text.split(/\r?\n/);
  const end=BigInt(parts.length-1);
  if(index>end||index===end&&parts.at(-1)==='')return bad('EndOfFileError',line);
  if(index===end)return bad('TruncatedRecordError',line);
  text=parts[Number(index)]; // bounded by maxBytes
 }
 if(!text.length)return bad('EmptyFileError',line);
 if(!/^[+-]?[0-9]+$/.test(text))return bad('NumberFormatError',line);
 return ok(BigInt(text));
}
const decimal=/^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$/;
function normal(x,nonzero,line){
 if(Number.isNaN(x))return bad('NaNError',line);
 if(!Number.isFinite(x))return bad('FloatOverflowError',line);
 if(nonzero&&Math.abs(x)<2**-1022)return bad('FloatUnderflowError',line);
 return ok(x);
}
function parseFloat64(bytes,line){
 const raw=decode(bytes,line);
 if(!raw.ok)return raw;
 const s=raw.value;
 if(/^[+-]?nan$/i.test(s))return bad('NaNError',line);
 if(/^[+-]?(?:infinity|inf)$/i.test(s))return bad('InfinityError',line);
 if(!decimal.test(s))return bad('NumberFormatError',line);
 return normal(Number(s),/[1-9]/.test(s.split(/[Ee]/,1)[0]),line);
}
function floating(name,xs,line){
 const input=parseFloat64(xs[0],line);
 if(!input.ok)return input;
 let result=input.value;
 if(name==='quotient_to_int'){
  const divisor=parseFloat64(xs[1],line);
  if(!divisor.ok)return divisor;
  if(divisor.value===0)return bad('DivideByZeroError',line);
  result/=divisor.value;
 }else if(name==='sqrt_to_int'){
  if(result<0)return bad('NegativeRootError',line);
  result=Math.sqrt(result);
 }
 const checked=normal(result,input.value!==0,line);
 if(!checked.ok)return checked;
 const whole=Math.trunc(result);
 return Number.isSafeInteger(whole)?ok(BigInt(whole)):bad('InexactIntegerError',line);
}
function invoke(name,xs,line,opts={}){
 const [value,count]=xs;
 switch(name){
  case 'read_file':{
   const x=read(value,line,opts);
   return x.ok?ok(new TextEncoder().encode(x.value)):x;
  }
  case 'read_int_file':case 'read_int_record':return integerFile(xs,line,opts);
  case 'float_to_int':case 'sqrt_to_int':case 'quotient_to_int':return floating(name,xs,line);
  case 'checked_size':
   if(value<0n||count<0n)return bad('NegativeSizeError',line);
   return value>count?bad('SizeLimitError',line):ok(value);
  case 'shift_left':
   if(count<0n)return bad('NegativeShiftError',line);
   if(count>maxShift)return bad('ShiftLimitError',line);
   try{return ok(value<<count)}catch{return bad('ShiftLimitError',line)}
  default:return {ok:false,code:'InternalError',line,message:'Unknown boundary adapter.'};
 }
}
return Object.freeze({ops,invoke,messages,maxBytes,maxShift});
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Boundary;
