# Your first Raptor program

Follow the [setup instructions](../README.md) and run these commands from the repository root on Linux x86-64. The examples use the included `./raptor` command.

## Find the loop that disappeared

Open [range-sums.rap](../examples/range-sums.rap). It adds the squares of the integers from 0 to 999,999.

```python
def calculate():
    return sum(x*x for x in range(1_000_000))
```

```sh
./raptor check examples/range-sums.rap
./raptor run examples/range-sums.rap
./raptor plan examples/range-sums.rap
```

1. `check` identifies `calculate` as the entry point and reports `"termination": "halt"`. A plain `def` asks the checker to establish termination.
2. `run` prints **333332833333500000**.
3. In the JSON from `plan`, find `detail.precomputed.value`. The same answer is already there. Raptor recognized a polynomial sum with a fixed bound and evaluated it during compilation.

Try changing the upper bound to `4` in a copy of the file. Predict the result before running it. The terms are 0, 1, 4 and 9.

## Pass live data to a function

In [functional.rap](../examples/functional.rap), the caller supplies readings and a calibration offset. The last function, `demo`, is the entry point.

```python
pure def score(readings: int[], transform: fn):
    return readings.iter().filter(|x| x > 0).map(transform).sum()

pure def demo(readings: int[], offset: int):
    let adjust = add_by(offset)
    let calibrated = compose(square, adjust)
    return score(readings, calibrated)
```

`--args` takes a JSON array with one element per argument. The inner array holds the readings. The second argument is the offset.

```sh
./raptor run examples/functional.rap --args '[[-3,0,2,4],1]'
./raptor run examples/functional.rap --args '[[-3,0,2,4],0]'
./raptor run examples/functional.rap --args '[[],99]'
```

The first call prints **34**. The filter keeps 2 and 4. `compose(square, adjust)` applies `adjust` first, so the sum is 3² + 5². With no offset the result is **20**. An empty list gives **0**.

For an integer parameter, pass a JSON integer or a string of decimal digits with an optional sign. For a list, pass a JSON array. A `text` parameter accepts a string encoded as UTF-8 or a list of bytes from 0 to 255. A three-byte list such as `[65,66,67]` and the string `"ABC"` have the same length. When a text argument contains a zero byte, `run` and `exec` use the VM with the checked source because a native command-line argument cannot contain that byte. The integer output and error exit status stay the same.

For programs with a step limit, supply `--fuel` separately from the arguments. The supported range is 0 through 9,007,199,254,740,991 so the VM can count each step exactly. Omitting a function argument is an arity error even if you supply a fuel limit.

Raptor resolves the callback during compilation. Its captured offset can vary on each call. Run `./raptor plan examples/functional.rap` and look for the line about visiting each element of `readings` once. The filter, map and sum share a single pass.

## Keep the executable

```sh
out=$(mktemp -d)
./raptor build examples/functional.rap -o "$out/score"
"$out/score" '[-3,0,2,4]' 1
./raptor verify "$out/score" --source examples/functional.rap
```

The executable takes two separate shell arguments and prints **34**. The adjacent `score.cert.json` receipt contains the source and build details. Keep it private if the source is private.

Run `verify` in the same checkout with the same compiler, CPU and environment. It checks the supplied source and repeats the build. Look for `"status": "reproduced"`. This tests build reproducibility. A formal proof of program behavior is a separate check for supported programs.

## Choose what happens at a boundary

In [divide.rap](../examples/divide.rap), `b: nonzero int` makes zero an invalid argument.

```sh
./raptor run examples/divide.rap --args '[12,3]'
./raptor run examples/divide.rap --args '[12,0]'
```

The first call prints **4**. The second deliberately fails with `InvalidError` and exit status 1.

Sometimes crossing a boundary is part of the calculation. [policies.rap](../examples/policies.rap) adds 10 to 250 and returns the result through five different 8-bit types.

```sh
./raptor run examples/policies.rap --args '[250,10]'
```

| Policy | Result | What happens to 260 |
| --- | ---: | --- |
| Wrap | 4 | Start over at 256 |
| Clamp | 255 | Stop at the upper limit |
| Reset | 0 | Return the lower limit |
| Middle | 127 | Return the integer midpoint |
| Reflect | 250 | Bounce five units back from 255 |

Open the file to see how the last three policies are defined in Raptor.

## Inspect a packed pixel

[foundation.rap](../examples/foundation.rap) puts one opacity bit and three five-bit color channels into a single integer.

```sh
./raptor layout examples/foundation.rap Pixel
./raptor run examples/foundation.rap --args '[1,31,0,31]'
```

The layout reports **16 bits**. The opaque magenta pixel encodes as **64543** (`0xFC1F`). The `shift` field tells you where each channel begins. Blue starts at bit 0, so changing the last argument from 31 to 30 reduces the answer by one.
