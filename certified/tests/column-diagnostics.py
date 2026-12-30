"""C11 and C++17 callers. Set CC and CXX to the compiler drivers to test."""
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = """halt def diff(x: int[3..90000], y: int[11..4294967295]) -> int:
    return x - y
"""
CLIENT = r"""
#include "columns.h"
#include <assert.h>
#include <string.h>

int main(void) {
    uint32_t a[64], b[64];
    int64_t out[64], prior[64];
    for (unsigned i=0; i<64; ++i) {
        a[i] = i ? 90000 : 3;
        b[i] = i ? UINT32_MAX : 11;
    }
    RaptorColumnResult r = raptorcheck_diff(NULL,NULL,NULL,0);
    assert(r.code==RAPTOR_COLUMN_OK && r.row==SIZE_MAX && !r.argument);
    r = raptorcheck_diff(a,b,out,64);
    assert(r.code==RAPTOR_COLUMN_OK && out[0]==-8 && out[63]==90000-(int64_t)UINT32_MAX);
    r = raptorcheck_checked_diff(a,a,out,64);
    assert(r.code==RAPTOR_COLUMN_RANGE && r.argument==2 && !r.row);
    r = raptorcheck_diff_checked(b,b,out,1);
    assert(r.code==RAPTOR_COLUMN_OK && !out[0]);
    memcpy(prior,out,sizeof out);
    r = raptorcheck_diff(NULL,b,out,64);
    assert(r.code==RAPTOR_COLUMN_NULL && r.argument==1 && r.row==SIZE_MAX);
    r = raptorcheck_diff(a,NULL,out,64);
    assert(r.code==RAPTOR_COLUMN_NULL && r.argument==2);
    r = raptorcheck_diff(a,b,NULL,64);
    assert(r.code==RAPTOR_COLUMN_NULL && r.argument==3);
    r = raptorcheck_diff(a,b,out,SIZE_MAX/sizeof(*out)+1);
    assert(r.code==RAPTOR_COLUMN_SIZE && !r.argument);
    r = raptorcheck_diff((const uint32_t*)(out+5),b,out,32);
    assert(r.code==RAPTOR_COLUMN_OVERLAP && r.argument==1);
    r = raptorcheck_diff(a,(const uint32_t*)out,out+1,32);
    assert(r.code==RAPTOR_COLUMN_OVERLAP && r.argument==2);
    a[63]=90001;
    r = raptorcheck_diff(a,b,out,64);
    assert(r.code==RAPTOR_COLUMN_RANGE && r.row==63 && r.argument==1);
    assert(r.lower==3 && r.upper==90000 && r.value==90001);
    b[17]=10;
    r = raptorcheck_diff(a,b,out,64);
    assert(r.code==RAPTOR_COLUMN_RANGE && r.row==17 && r.argument==2);
    assert(r.lower==11 && r.upper==UINT32_MAX && r.value==10);
    a[17]=2;
    r = raptorcheck_diff(a,b,out,64);
    assert(r.code==RAPTOR_COLUMN_RANGE && r.row==17 && r.argument==1 && r.value==2);
    assert(memcmp(prior,out,sizeof out)==0);
    return 0;
}
"""

MOCK = r"""
#include "columns.h"
#include <assert.h>
static unsigned calls;
bool raptor_diff(const uint32_t *a, const uint32_t *b, int64_t *out, size_t n) {
    assert(a && b && out && n);
    return ++calls == 1;
}
int main(void) {
    uint32_t value = 13;
    int64_t out = -1;
    RaptorColumnResult r = raptorcheck_diff(&value,&value,&out,1);
    assert(r.code==RAPTOR_COLUMN_OK && calls==1);
    r = raptorcheck_diff(&value,&value,&out,1);
    assert(r.code==RAPTOR_COLUMN_INTERNAL && r.row==SIZE_MAX && !r.argument && calls==2);
    return 0;
}
"""

IGNORED = r"""
#include "columns.h"
int main(void) { raptorcheck_diff(NULL,NULL,NULL,0); return 0; }
"""


def test(work):
    files = ['diff.rap', 'checked_diff.rap', 'diff_checked.rap']
    for file in files:
        (work/file).write_text(SOURCE)
    sp.run([sys.executable, ROOT/'raptor','columns',*files,'-o','build'], cwd=work,
           check=True,stdout=sp.DEVNULL)
    for compiler,standard,ext in [(os.getenv('CC','gcc'),'c11','c'),
                                   (os.getenv('CXX','g++'),'c++17','cpp')]:
        src = work/('caller.'+ext)
        exe = work/'test'
        command = [compiler,'-std='+standard,'-Wall','-Wextra','-Werror','-pedantic',
                   '-I',work/'build','-O3','-fsanitize=undefined',
                   '-fsanitize-undefined-trap-on-error',src,'-o',exe]
        lib = work/'build/columns.so'
        for code, libraries in ((CLIENT,[lib]), (MOCK,[])):
            src.write_text(code)
            sp.run(command+libraries,check=True)
            sp.run([exe],check=True)
        src.write_text(IGNORED)
        rejected = sp.run(command+[lib],text=True,capture_output=True)
        if not rejected.returncode or 'unused-result' not in rejected.stderr:
            raise AssertionError('Expected -Werror=unused-result: '+rejected.stderr)
        print('PASS batch diagnostics, overlap, first bad row, ignored result',compiler)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        test(Path(temp))
