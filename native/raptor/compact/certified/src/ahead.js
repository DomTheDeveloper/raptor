'use strict';
/* A search for ranges that is likely to be needed next, started in a second thread: the one of
   tight.js for smaller inputs, or the one of smart.js for all of them. A search is a matter of
   the source only, so it finds the same as it would later.
   If the thread cannot start, fails or takes too long, the caller does the search itself. */
const T=require('worker_threads');
if(!T.isMainThread&&T.workerData?.raptor){
 require('./plugins.js').enable(T.workerData.plugins);
 const {source,narrow,known,promised,port,done}=T.workerData;let out=null;
 try{if(narrow)out={functions:require('./tight.js').narrow(source,narrow,known)};else{const r=require('./smart.js').find(source,{promised});out={source:r.source,changed:r.changed}}}catch{}
 // What cannot be sent is worked out again by the caller.
 try{port.postMessage(out)}catch{port.postMessage(null)}
 Atomics.store(done,0,1);Atomics.notify(done,0);
}
function start(source,more={}){
 try{
  const done=new Int32Array(new SharedArrayBuffer(4)),{port1,port2}=new T.MessageChannel();
  const w=new T.Worker(__filename,{workerData:{raptor:true,source,...more,port:port2,done,plugins:require('./plugins.js').names()},transferList:[port2]});
  w.on('error',()=>{});w.unref();port1.unref();
  const stop=()=>{port1.close();w.terminate()};
  // What was found, or null.
  return {stop,wait(most=60000){Atomics.wait(done,0,0,most);const r=T.receiveMessageOnPort(port1);stop();return r?.message||null}};
 }catch{return {stop(){},wait:()=>null}}
}
module.exports={start};
