# Faster checked kernels

The usual build and library commands use the following rewrites automatically when their guards succeed. Source stepping stays on the VM path.

* Euclid uses the smaller of a remainder and its complement, then looks up the last division chain below 128. The table costs 16 KiB per emitted copy before any linker merging. Reversal and digit counts use bounded radix groups. A high group determines whether to count low-group padding.
* The compiler narrows piecewise linear sums only after checking continuity and upper bounds. It can test a pair of matching input intervals with one maximum of unsigned offsets. A cyclic difference uses a whole-period bias.
* Pure functions of remainders may use multiple residue axes. At most 16,384 representatives are evaluated within a shared step budget. For larger outputs a scaled linear predictor is accepted only when the exact difference at every index fits a signed byte and every intermediate fits. The emitted code adds that difference back.
* Byte stream reductions use independent multiply-add accumulators, absolute-difference instructions, packed decimal masks, and delimiter positions. For runs, parity, parentheses and sliding predicates, an overlapping load ending at the last byte can replace a scalar tail. Only the unseen suffix counts. The scalar route remains available through `RAPTOR_NO_AVX2`.

On targets that enable AVX-512BW, Clang can classify 64 bytes at once in window predicates, delimiter searches and balance checks. Define `RAPTOR_NO_AVX512` to disable this explicit path. The surrounding C++ compiler still follows its own target flags. For short energy sums the AVX2 path counts the first 32 bytes and only the unseen positions in the last 32. Clang with AVX-512BW can load 1 to 64 bytes with zero fill, split the even and odd bytes and compute the squared sum in two vector multiply-adds.

For sparse parenthesis blocks, the PEXT instruction packs the event bits in input order on x86-64 targets with BMI2. A set bit means close. When the incoming depth cannot cover all closes, at most eight events can be checked by one 256-byte table of maximum prefix deficits. Trailing zero bits represent opens, which cannot increase that maximum. The final depth uses the original counts. Denser ambiguous blocks use ordered event iteration. Define `RAPTOR_NO_BMI2` to disable the table.

## Verification

[Lean models](../proofs/selection/) cover the arithmetic transformations, table layouts, mask positions, stream partitions, range checks and the lifting of pointwise equality to maps and sums. They assume the matched semantics and stated bounds. They do not verify the JavaScript matcher, x86 encoders, optimizing host compiler or execution time. See [the polynomial model](../proofs/multirom/Polynomial.lean) and [the RTL tests](../tests/multirom/replay.js) for the FPGA path.

```sh
for file in proofs/selection/*.lean proofs/multirom/*.lean; do lean -DwarningAsError=true "$file" || exit 1; done
node certified/tests/wordselect.js
node certified/tests/selection.js
ASAN_OPTIONS=detect_leaks=0 ASAN=1 node certified/tests/streamselection.js

node tests/multirom/replay.js
```
