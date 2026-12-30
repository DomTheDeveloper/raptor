"""Place every short input just before an inaccessible page on Linux."""
from pathlib import Path
import os
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
emit = """
const e=require('./certified/src/engine'), f=require('./certified/src/fast');
const source='def energy(data: text):\\n    var s = 0\\n    for b in data:\\n        s += b*b\\n    return s';
process.stdout.write(f(e.compile(source),'raptor_energy'));
"""
cpp = subprocess.check_output(['node','-e',emit],cwd=root,text=True)
assert 'loaddquqi512_mask' in cpp
cpp += r"""
#include <cassert>
#include <unistd.h>
#include <sys/mman.h>
int main(){
    const long page=sysconf(_SC_PAGESIZE);
    assert(page>=256);
    auto p=static_cast<uint8_t*>(mmap(nullptr,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0));
    assert(p!=MAP_FAILED && mprotect(p+page,page,PROT_NONE)==0);
    for(int n=0;n<=256;++n){
        uint8_t* data=p+page-n;
        for(int seed=0;seed<256;++seed){
            int64_t s=0,out=-1;
            for(int j=0;j<n;++j){
                data[j]=(seed+91*j)&255;
                s+=data[j]*data[j];
            }
            assert(raptor_energy_try(data,n,&out)&&s==out);
        }
    }
    assert(munmap(p,2*page)==0);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'check'
    for flags in [[],['-DRAPTOR_NO_AVX512'],['-DRAPTOR_NO_AVX2']]:
        subprocess.run([*shlex.split(os.getenv('CXX','clang++')),'-std=c++17','-O3','-march=native',
                        *flags,'-x','c++','-','-o',exe],input=cpp,text=True,check=True)
        subprocess.run([exe],check=True)
print('PASS 65,792 exact-end energy cases in each of three builds')
