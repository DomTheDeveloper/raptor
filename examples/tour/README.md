# Raptor by example

Pick a source file, predict its output and try a different input. Each of these 32 programs stands on its own. Follow the [Linux setup](../../README.md#run-it) first, then run the commands from the repository root.

[Basics](#basics) · [Collections](#collections) · [Pixels](#pixels) · [Compiler shortcuts](#compiler-shortcuts)

## Run a program

What time is it five hours after 22:00? Open [clock-shift.rap](basics/clock-shift.rap) and look at the return type.

```python
type Hour = wrap int{0..23}

def shift(hour: int[0..23], offset: int) -> Hour:
    return hour + offset
```

```sh
./raptor run examples/tour/basics/clock-shift.rap --args '[22,5]'
./raptor run examples/tour/basics/clock-shift.rap --args '[0,-1]'
```

The first call prints `3`. The second prints `23`. The same addition works in both directions because `Hour` wraps at each end of its range.

## Check your changes

The [example runner](run.py) accepts a program name, a section name or `--all`. It runs the same `./raptor run` command you would type and compares its output with the stored answer. With no arguments it lists the programs.

```sh
python3 examples/tour/run.py clock-shift
python3 examples/tour/run.py pixels
python3 examples/tour/run.py --all
```

Each section links to all its test inputs. The tables show the first case for each program. Copy the input into `--args` inside single quotes.

## Basics

Try the two boundary policies side by side. Add 5 to 22 on the clock, then add 5 to a battery already at 98 percent. The clock wraps to 3, while the battery stops at 100.

```sh
./raptor run examples/tour/basics/battery.rap --args '[98,5]'
```

| Source | What to try | Input | Output |
| --- | --- | --- | ---: |
| [scoreboard.rap](basics/scoreboard.rap) | Count free throws, two-pointers and three-pointers with one expression. | `[5,14,7]` | `54` |
| [train-fare.rap](basics/train-fare.rap) | Follow the early returns to find the ticket price in cents for a given age. | `[16]` | `125` |
| [leap-year.rap](basics/leap-year.rap) | Check the 400-year exception before the general rule for centuries. | `[2000]` | `1` |
| [next-departure.rap](basics/next-departure.rap) | Use a positive interval and a remainder to find the wait in minutes. | `[37,15]` | `8` |
| [clock-shift.rap](basics/clock-shift.rap) | Let the return type wrap the hour into the range from 0 to 23. | `[22,5]` | `3` |
| [battery.rap](basics/battery.rap) | Clamp the new charge to a percentage even when a change overshoots. | `[91,20]` | `100` |
| [digit-sum.rap](basics/digit-sum.rap) | Remove one decimal digit per call until the base case fits in a single digit. | `[2026]` | `10` |
| [quiz-score.rap](basics/quiz-score.rap) | Match a named error so an empty quiz can display a different value from a zero score. | `[2,3]` | `66` |

[See all 32 input and output pairs](basics/cases.json)

## Collections

For a function that takes one list, the outer brackets hold the arguments and the inner brackets hold the samples. A flat summit has no single highest point. Compare the outputs `2` and `0`.

```sh
./raptor run examples/tour/collections/count-peaks.rap --args '[[1,4,2,5,3,3]]'
./raptor run examples/tour/collections/count-peaks.rap --args '[[1,2,2,1]]'
```

| Source | What to try | Input | Output |
| --- | --- | --- | ---: |
| [heating-demand.rap](collections/heating-demand.rap) | Filter cooler days and add their shortfalls in a single comprehension. | `[[12,19,18,15],18]` | `9` |
| [pack-orders.rap](collections/pack-orders.rap) | Bind the box size once with partial and map the resulting function over orders. | `[[5,6,7,0],6]` | `4` |
| [print-queue.rap](collections/print-queue.rap) | Carry the pending page count through each minute with a left fold. | `[[12,1,0,9],5]` | `4` |
| [goal-streak.rap](collections/goal-streak.rap) | Track both the current run and the longest run seen so far. | `[[4500,8200,9000,3500,8100,8000,9200],8000]` | `3` |
| [deepest-drop.rap](collections/deepest-drop.rap) | Compare each reading with the highest level reached so far. | `[[7,2,9,6,3,11]]` | `6` |
| [count-peaks.rap](collections/count-peaks.rap) | Use neighboring samples to distinguish sharp peaks from flat ridges. | `[[1,4,2,5,3,3]]` | `2` |
| [storm-windows.rap](collections/storm-windows.rap) | Add the incoming hour and subtract the outgoing hour from a rolling total. | `[[1,2,5,3,1,0],9]` | `2` |
| [podium.rap](collections/podium.rap) | Accumulate counts for teams 1 through 3 and break ties by team number. | `[[3,1,2,3,2,3]]` | `3` |

[See all 32 input and output pairs](collections/cases.json)

## Pixels

Feed the same orange pixel to two functions. One converts the color into a brightness value of `152`. The other stores the color in a 16-bit word with the value `64512`. Inspect the layout to see why green gets an extra bit.

```sh
./raptor run examples/tour/pixels/grayscale.rap --args '[255,128,0]'
./raptor run examples/tour/pixels/rgb565.rap --args '[255,128,0]'
./raptor layout examples/tour/pixels/rgb565.rap RGB565
```

| Source | What to try | Input | Output |
| --- | --- | --- | ---: |
| [grayscale.rap](pixels/grayscale.rap) | Use integer weights to preserve neutral gray values. | `[255,128,0]` | `152` |
| [rgb565.rap](pixels/rgb565.rap) | Quantize three channels and pack the result into one 16-bit word. | `[255,128,0]` | `64512` |
| [alpha-blend.rap](pixels/alpha-blend.rap) | Mix a foreground channel with an opaque background using an 8-bit opacity. | `[220,40,128]` | `130` |
| [bilinear.rap](pixels/bilinear.rap) | Interpolate four corners with fixed-point coordinates and round just once. | `[10,70,130,250,64,128]` | `93` |
| [box-blur.rap](pixels/box-blur.rap) | Accumulate nine samples from a fixed-size patch and round their mean. | `[[0,0,0,0,255,0,0,0,0]]` | `28` |
| [sharpen.rap](pixels/sharpen.rap) | Boost local contrast and let the return type saturate the result. | `[100,85,90,95,100]` | `130` |
| [sobel.rap](pixels/sobel.rap) | Compare weighted columns of a 3×3 patch to detect vertical edges. | `[[10,50,90],[20,50,100],[10,50,90]]` | `320` |
| [ordered-dither.rap](pixels/ordered-dither.rap) | Tile four thresholds with coordinate parity to turn a gray value into black or white. | `[128,10,8]` | `255` |

[See all 36 input and output pairs](pixels/cases.json)

## Compiler shortcuts

A tournament with one million teams has `499999500000` distinct matches. Open [round-robin.rap](shortcuts/round-robin.rap), then look for `polynomial-jump` and degree 2 in the plan. Each team meets every earlier team once, giving $n(n-1)/2$ games.

```sh
./raptor plan examples/tour/shortcuts/round-robin.rap
./raptor run examples/tour/shortcuts/round-robin.rap --args '[1000000]'
```

The drum machine illustrates a different shortcut. It repeats a 16-step pattern with four kicks. There are exactly 62,500,000,000 complete patterns in a trillion ticks, so the answer is `250000000000` for any starting step. For just 12 ticks starting at zero, count the hits at steps 0, 4, 8 and 11.

```sh
./raptor plan examples/tour/shortcuts/drum-machine.rap
./raptor run examples/tour/shortcuts/drum-machine.rap --args '[1000000000000,7]'
./raptor run examples/tour/shortcuts/drum-machine.rap --args '[12,0]'
```

| Source | What to try | Input | Output |
| --- | --- | --- | ---: |
| [chessboard.rap](shortcuts/chessboard.rap) | The compiler evaluates the entire sum once, counting squares of all eight sizes. | `[]` | `204` |
| [concert-length.rap](shortcuts/concert-length.rap) | Raptor folds the 32 bars into 64 seconds and leaves the duration of the pauses to the caller. | `[15]` | `94` |
| [calendar.rap](shortcuts/calendar.rap) | The month and leap flag admit just 24 combinations, so Raptor tabulates every result. | `[3,1]` | `61` |
| [tile-paths.rap](shortcuts/tile-paths.rap) | Raptor replaces the branching recursion with a table of layout counts for lengths zero through 60. | `[12]` | `12` |
| [round-robin.rap](shortcuts/round-robin.rap) | Raptor turns both loops into a quadratic formula for the number of games. | `[16]` | `120` |
| [filling-tank.rap](shortcuts/filling-tank.rap) | Raptor computes the volume with a quadratic formula that keeps both pump settings live. | `[5,10,2]` | `70` |
| [drum-machine.rap](shortcuts/drum-machine.rap) | Raptor finds the 16-step cycle and sums whole repeats before counting the final beats. | `[12,0]` | `4` |
| [carousel.rap](shortcuts/carousel.rap) | Raptor detects repeating seat numbers at run time and skips complete cycles. | `[10,5]` | `2` |

[See all 30 input and output pairs](shortcuts/cases.json)

Next, [build an executable and replay it](../../docs/guide.md#keep-the-executable) or explore [more examples](../README.md).
