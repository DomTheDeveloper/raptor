#![no_std]
#[no_mangle]
pub unsafe extern "C" fn rust_shared(q:*const i32,p:*const i32,n:usize,out:*mut i64){
    let a=core::slice::from_raw_parts(q,n);
    let b=core::slice::from_raw_parts(p,n);
    let (x,y)=a.iter().zip(b).fold((0i64,0i64),|(x,y),(&u,&v)|
        (x+u as i64,y+(u as i64)*(v as i64)));
    *out=x;*out.add(1)=y;
}
