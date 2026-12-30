"""Use the C ABI emitted by raptor columns, with row-level results."""
import ctypes as c
from pathlib import Path
import sys

lib = c.CDLL(str(Path(sys.argv[1]).resolve()))
encode = lib.raptor_coordinate
word, result = c.c_uint32, c.c_int64
encode.argtypes = [c.POINTER(word), c.POINTER(word), c.POINTER(result), c.c_size_t]
encode.restype = c.c_bool

x = (word * 4)(0, 1, 2, 3)
y = (word * 4)(0, 3, 1, 5)
out = (result * 4)()
if not encode(x, y, out, len(x)) or list(out) != [0, 13, 7, 41]:
    raise RuntimeError('coordinate mapping failed')
print('Encoded coordinates', list(out))

previous = list(out)
y[3] = 1000001
if encode(x, y, out, len(x)) or list(out) != previous:
    raise RuntimeError('batch rejection failed')
print('Rejected invalid final row. Output unchanged', list(out))
