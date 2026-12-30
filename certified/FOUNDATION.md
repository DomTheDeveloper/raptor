# From a bit to a pixel

Open [foundation.rap](src/foundation.rap). The Node compiler evaluates these declarations once, using the same type evaluator as an application. Every program gets its own scope. Local names can shadow library names without changing the library's definitions.

```raptor
type bit = int{0..1}
type Bit = bit
type Bits(n: int) = bit[=n]
type UnsignedCode(n: int{0..4096}) = Int(0, (1 << n) - 1)
type Packed(T: type) = UnsignedCode(BitWidth(T))
type UInt(n: int{1..128}) = Packed(Bits(n))
type UInt8 = UInt(8)
type Byte = UInt8
type WrappingByte = Wrap(Byte)
```

Write `bit[=8]` for a sequence of eight bits, `byte` for an unsigned byte or `uint(5)` for a five-bit unsigned value. The original names also work. `Bits(8)` is an indexable sequence. `Byte` is one number from 0 through 255. `SInt(8)` gives the range −128 through 127. The imported Rust-style integer names get their bounds from the same definitions. The arithmetic rule is independent of width. You can choose `Wrap(Byte)`, `Clamp(Byte)`, `Fit(Byte)`, or [a policy of your own](POLICIES.md).

## Make a color

The [runnable example](../examples/foundation.rap) uses nested objects.

```raptor
type Channel = UInt(5)

object RGB:
    red: Channel
    green: Channel
    blue: Channel

object Pixel:
    opaque: Bit
    color: RGB

type PixelWord = Packed(Pixel)

def encode(pixel: Pixel) -> PixelWord:
    return packed(pixel)

def decode(word: PixelWord) -> Pixel:
    return from_bits(Pixel, word)
```

From the repository root, run the following commands.

```sh
node certified/src/layout.js examples/foundation.rap Pixel
node certified/src/raptor run examples/foundation.rap '[1,31,0,31]'
node certified/src/raptor preview-native examples/foundation.rap /tmp/raptor-pixel
/tmp/raptor-pixel 1 31 0 31
```

Both executions return **64543** (`0xFC1F`). The full project driver exposes the first command as `./raptor layout examples/foundation.rap Pixel`. Inside a program, `packed_width(Pixel)` yields 16.

| Field | Bits | Value | Contribution |
|---|---:|---:|---:|
| opaque | 15 | 1 | 32768 |
| color.red | 14–10 | 31 | 31744 |
| color.green | 9–5 | 0 | 0 |
| color.blue | 4–0 | 31 | 31 |

Each field stores the value minus its lower bound. A constant field uses zero bits. An interval of −3 through 3 needs three bits, and code 7 is invalid. The decoder checks the entire word and every field, including fields the caller never reads. Unproved conversions can fail checking with `RangeError`. A bad external argument fails with `InvalidError`. For example, green = 32 is invalid. Signed fields use this same offset convention. Choose a separate explicit conversion for a two's-complement wire format.

## What the compiler can erase

- The [encoder test](tests/packed.js) checks every one of the 65,536 words in the VM and native code. The automatic encoder and the equivalent Raptor arithmetic expression produced identical C++ and identical object files in this build.
- The native word backend automatically packs eligible private fixed-size arrays of bounded integers and nested finite records when that shrinks storage. It rounds rows to 1, 2, 4, 8, 16, 32 or 64 bits. Adjacent sub-byte rows share a byte. Logical field order is independent of machine byte order. Private storage is not a wire format.
- Inputs, escaping buffers, shared storage, views and unsupported layouts keep their original representation. Ordinary individual objects can stay in registers. A statically bounded nonnegative sum over local storage can use a single final overflow check. The [storage tests](tests/storage-native.js) exercise this path, output guards and exact fallback.
- `BitWidth` computes a logical width for finite intervals, booleans, fixed arrays, grids and supported records. `Packed(T)` constructs an integer domain up to 4,096 bits. Explicit `packed` and `from_bits` operate on supported objects. The auto-packer has a separate 64-bit row limit. Exact `num`, arbitrary `int`, variable-length data and handles need their own representations. The compiler still supplies primitives such as `Int`, `Array` and `BitWidth`. The Node front end loads the source automatically. A standalone browser bundle needs the prelude source and loader for those definitions.
- Packing can trade smaller storage for extra instructions on reads and writes.

## Check the model and implementation

[Foundation.lean](../proofs/foundation/Foundation.lean) proves field widths, round trips, injectivity and exact validation of canonical words. [Storage.lean](../proofs/foundation/Storage.lean) covers masked updates, disjoint reads, addressing, broadcast and bounded accumulation. These are mathematical models. The JavaScript implementation, generated C++ and CPU execution are tested separately.

```sh
for proof in proofs/foundation/*.lean; do lean -DwarningAsError=true "$proof" || exit 1; done
for suite in foundation fields-bool packed storage-native column-arithmetic; do
    node "certified/tests/$suite.js" --native || exit 1
done
node certified/tests/storage-perf.js --verify
```
