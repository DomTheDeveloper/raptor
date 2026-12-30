"""Exercise GNU objdump's optional vector encoding marker."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'comparison/code/stack'))
from audit import instruction, StackError

listing = 'vpsrlq $0x20,(%rdi,%rsi,4),%ymm1'
encoding = bytes.fromhex('62 f1 f5 28 73 14 b7 20')
expected = ('vpsrlq', '$0x20,(%rdi,%rsi,4),%ymm1')
assert instruction('{evex} '+listing, encoding, 0) == expected
assert instruction(listing, encoding, 0) == expected
for desc,raw in [('{evex}',encoding), ('{evex} bogus',encoding),
                 ('{evex} '+listing,b'\x00'*8), ('{evex} '+listing,b'\x62')]:
    try:
        instruction(desc,raw,0)
    except StackError:
        continue
    raise AssertionError(desc)
print('EVEX disassembly checks passed')
