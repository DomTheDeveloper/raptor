# Termination checks

For the general frontend, every function has a termination mode. The default is `halt`. Use `node certified/src/raptor halt FILE` to inspect the entry point.

| Keyword | It says | Proof |
|---|---|---|
| `def` or `halt def` | Every admitted input reaches a return. | Required |
| `nohalt def` | No admitted input does. | Required |
| `splithalt def` | Every input is decided: some return, and all others never do. | Required |
| `somehalt def ... when n >= 0` | Every input that meets the condition returns. Nothing is said about the others. | Required |
| `mayhalt def` | No termination claim. | Not required |

**The compiler checks termination claims.** If it cannot establish the claim, it refuses the program and gives a diagnostic.

```text
UnboundedError at line 3 — The step may skip the target or move away from the bound. It halts when n >= 0. It never halts when n <= -1. Use mayhalt def to make no claim.
```

**`mayhalt` leaves termination open.** Other checks, such as those for division and indexing, still apply. See [safety checks](SAFETY.md).

**A `halt` claim covers every function it calls, and every function those call.** If one of them has no proof, the claim is refused, even when the arguments at that call would halt:

```raptor
mayhalt def down(n: int) -> int:
    var x: int = n
    while x != 0:
        x -= 1
    return x

halt def total(n: int) -> int:
    return down(5) + n
```

```text
UnboundedError at line 8 — down has no halting proof. Declare it with halt def to see what is missing.
```

Every plain function, including a helper, needs a proof. A caller that promises to halt also needs a proof for every function it calls, even if a helper opted out.

`raptor halt FILE` asks the same question about the last function of a program, whatever its keyword says, and gives the reason:

| Answer | Keyword that fits |
|---|---|
| Halts | `halt def` |
| Never halts | `nohalt def` |
| Depends on the input, and every input is decided | `splithalt def` |
| Only some inputs are known to halt | `somehalt def`, and the machine prints the condition |
| Unknown | `mayhalt def` |

When bounds are available, the report can include [source steps and working storage](COST.md#numbers-instead-of-formulas).

```text
Proved for every admitted input
  Time    Θ(n^2), at most 6,007,005 steps
  Memory  Θ(1), at most 5 words (40 bytes)
```

The older words still work: `finite` means `halt`, `forever` means `nohalt` and `open` means `mayhalt`.

## `halt`: it always halts

The proof is a **quantity with a floor that falls on every trip**. It cannot fall forever.

```raptor
halt def halve(n: int) -> int:
    require n >= 0
    var x: int = n
    while x > 0:
        x = x / 2
    return x
```

```text
HALTS · halve

Halts for every admitted input
  In the loop on line 4, x falls on every trip and has a floor, so the trips run out.
```

If no single quantity falls every time, several are compared in order, like the letters of a word. If the compiler finds no such proof by itself, it asks the halting machine.

Recursion works the same way, also with a call inside another call. This is Ackermann's function:

```raptor
halt def ackermann(m: int, n: int) -> int:
    require m >= 0
    require n >= 0
    if m == 0:
        return n + 1
    if n == 0:
        return ackermann(m - 1, 1)
    return ackermann(m - 1, ackermann(m, n - 1))
```

```text
HALTS · ackermann

Halts for every admitted input
  Every call lowers the first of (m, n) that changes. Each has a floor, so the calls run out.
```

Here the compiler must also know that the inner call returns at least 0, because `n` must not be negative. It guesses such facts from the tests and the simple returns, assumes them about the function's own calls, and drops every guess that a return does not prove. McCarthy's 91 function needs this too, with a result above `n - 11`:

```raptor
halt def m91(n: int) -> int:
    if n > 100:
        return n - 10
    return m91(m91(n + 11))
```

```text
HALTS · m91

Halts for every admitted input
  Every call lowers -n, which has a floor, so the calls run out.
```

### If the compiler needs help

Two optional lines tell it what to try. Both are checked, and a wrong one is always refused, under any keyword.

- `decreases` names what falls: one expression, or several in dictionary order. Write it below the `require` lines of a recursive function, or first in a `while` loop.
- `invariant` names a condition that is true at the start of every trip. Write it first in a loop.

```raptor
halt def trade(a: int, b: int) -> int:
    var x: int = a
    var y: int = b
    while x > 0 and y > 2:
        decreases 5 * x + 2 * y
        if x * x > 3 * y:
            x -= 1
            y += 2
        else:
            x += 1
            y -= 3
    return x + y
```

```text
HALTS · trade

Halts for every admitted input
  In the loop on line 4, 5 * x + 2 * y falls on every trip and has a floor, so the trips run out.
```

Here `x` and `y` both go up and down, and the machine finds no proof alone. With the hint the proof is short: each branch lowers `5 * x + 2 * y` by 1.

They use `+`, `-`, `*`, variables, numbers and `len`.

## `nohalt`: it never halts

The proof is a **condition that lasts**. It is true at the start, every trip keeps it true, and while it is true no exit can be taken.

```raptor
nohalt def stream(n: int):
    print(n)
    return stream(n + 1)
```

```text
NEVER HALTS · stream

Never halts for every admitted input
  Every path through the function calls it again, so nothing returns.
```

The text may still contain a `return`. The machine finds that `while x * x >= 0` never ends, so a `return` below it is never reached.

## `splithalt`: every input is decided

The machine **splits the inputs** and proves each part on its own, with a falling quantity for one side and a lasting condition for the other.

```raptor
splithalt def countdown(n: int) -> int:
    if n == 0:
        return 0
    return countdown(n - 2)
```

```text
DEPENDS ON THE INPUT · countdown

Halts when n >= 0 and n is even
  In the recursion, n falls on every trip and has a floor, so the trips run out.
  Example: countdown(0) returns 0.

Never halts when n <= -1
  In the recursion, n <= -1 holds before the first trip, and each trip keeps it true. It rules out every exit.
  Example: countdown(-1).

Never halts when n is odd
  In the recursion, n + 2 * trips == the first n holds before the first trip, and each trip keeps it true. Because n is odd, it rules out every exit.
  Example: countdown(1).
```

When the halting side can be written as a `require`, the machine prints the program with that line added. The compiler has already proved that it halts.

A `splithalt` claim needs a proof for every input: this one halts, or this one never does. If any input stays open, the claim is refused and the message names what is not decided. There must be inputs of both kinds. Otherwise the message says to use `halt def` or `nohalt def`.

You can write the condition down as well, after `when`. Then the compiler checks that it is **exactly** right, neither too wide nor too narrow. This one is too wide:

```raptor
splithalt def countdown(n: int) -> int when n >= 0:
    if n == 0:
        return 0
    return countdown(n - 2)
```

```text
NotDependentError at line 1 — The condition of a splithalt function must hold for exactly the inputs that halt. Among the inputs that meet it, it never halts when n is odd.
```

With `when n >= 0 and n % 2 == 0` it is accepted.

A function that reads input can also be `splithalt`. Then "decided" can mean that the machine proved both: some answers lead to a return, and others keep it running forever.

A call to a `nohalt` function counts as an endless loop, so this is also a `splithalt` function:

```raptor
nohalt def serve(n: int):
    print(n)
    return serve(n + 1)

splithalt def start(n: int) -> int:
    if n < 0:
        return 0
    return serve(n)
```

```text
DEPENDS ON THE INPUT · start

Halts when n <= -1
  No run gets as far as the call to serve on line 8, which never returns.
  Example: start(-1) returns 0.

Never halts when n >= 0
  The call to serve on line 8 never returns.
  Example: start(0).
```

## `somehalt`: only these inputs

Often only some inputs matter, and nobody wants to prove that the others run forever. `somehalt` names the inputs that halt, after `when`:

```raptor
somehalt def collatz(n: int) -> int when n <= 100:
    var x: int = n
    while x > 1:
        if x % 2 == 0:
            x = x / 2
        else:
            x = 3 * x + 1
    return x
```

```text
UNKNOWN · collatz

The claim is proved: it halts when n <= 100.

Halts when n <= 2
  In the loop on line 3, x falls on every trip and has a floor, so the trips run out.
  Example: collatz(0) returns 0.

Halts when n is 3 to 5, 7, 10, 12, 27, 99 to 101   (shown by running)
  It returned 1 after 7 trips.

Not decided: n >= 3.

Keyword: somehalt def, as declared.
```

Nobody knows whether this halts for every number. For `n <= 100` the compiler proves it: a falling quantity settles `n <= 2`, and it runs each of the 98 inputs that are left. That works when the condition leaves only a few thousand inputs. With `when n >= 1` the claim is refused, because no proof is known.

A condition that is wrong is refused with the inputs that break it:

```raptor
somehalt def countdown(n: int) -> int when n >= -5:
    if n == 0:
        return 0
    return countdown(n - 1)
```

```text
UnboundedError at line 1 — This promise is false. Among these inputs, it never halts when n <= -1. It halts when n >= 0. Use mayhalt def to make no claim.
```

- **The condition compares integer inputs and lengths**, as in `0 <= n < 10`, `n % 2 == 0`, `a <= b or b == 0` or `len(xs) >= 1`. For negative numbers `%` keeps the sign, so `-3 % 2` is `-1`.
- **It is no requirement.** `require n >= 0` forbids other inputs. `when n >= 0` allows them, makes no promise about them, and teaches the other checks nothing. An index or a divisor must be safe for every input.
- **Promising less than is true is fine.** A condition that holds for every input, or for none, is refused.
- **A `halt` function cannot call it**, and it cannot call a `splithalt` function either, even with an argument that is known to halt. A `halt` function needs callees that always halt.

`raptor halt` prints a condition that the compiler accepts when it can decide only a part.

## `mayhalt`: no claim

Use this explicit opt-out for a loop or recursion whose termination is still open.

```raptor
mayhalt def hailstone(n: int) -> int:
    require n >= 1
    ensure result >= 1
    if n == 1:
        return 1
    if n % 2 == 0:
        return hailstone(n / 2)
    return hailstone(3 * n + 1)
```

```text
UNKNOWN · hailstone
```

Nobody has proved that this halts for every input, so `halt def` is refused here. The `ensure` line is still proved. For a function without a halting proof it means: **if** it returns, the result is at least 1.

## Ask about one input

```bash
certified/src/raptor halt examples/halting/collatz.rap '[27]'
```

Here a run can be enough. If it returns, it halts. If every variable that can steer the program returns to an earlier value, it repeats forever. A run that is only long proves nothing, and the machine then says so. Add `--json` for data. When the inputs have ranges with at most 4,096 combinations, the machine can run them all.

## Compile to native code

Run the example from the repository root.

```bash
./raptor build examples/halting/gcd.rap -o gcd
./gcd 12 18 1000000
```

All five keywords compile. A program without a halting proof can take a **step limit as its last argument**, here one million. One step is one trip of a `while` loop, or one call of a function to itself, in a function without a proof. The program stops with `FuelExhaustedError` when it needs one more step than the limit. Without a limit it runs until it returns or you stop it.

Recursion that is not a tail call needs memory for each open call, unless the compiler can turn it into a loop. A native program uses up to a quarter of the free memory for that, and the interpreter keeps up to a million open calls. After that, the program stops with `HostLimitError`.

For eligible pure computations, the compiler can try machine-word arithmetic first, then retry with exact integers if an intermediate value overflows. The runtime retains the original step limit for the retry.

A program can read with `read_byte` and write with `write_int`. A `nohalt` function can process a stream continuously. A tail call cannot pass on a list that the function created.

## What a proof buys

### Speed

The proofs are not only for reading. The native compiler uses them:

| What is proved | What the program leaves out |
|---|---|
| It halts | The step counter |
| How far each number goes, for inputs up to 2^31 - 1 | Overflow tests, range tests and index tests. One test of the inputs at the start picks this version |
| Both numbers of a division are below 2^32 | The slow 64-bit division |
| A loop does not change a divisor | The division. It multiplies by a reciprocal, and one comparison corrects it |
| How many trips are left in a loop with big numbers, and each trip is a sum of products | The trips. It multiplies a few matrices or a tree of products |

[Fast.lean](proof/Fast.lean) covers specific reciprocal, rounding and loop rules.

## Can we always tell?

There are three questions, from easy to hard:

1. The program has no inputs. Does it halt?
2. The inputs are known. Does it halt?
3. Which inputs make it halt, and which make it run forever?

A guarantee depends on one thing: **do the numbers stay within some range?** You do not have to declare it. The machine can find it.

| | Every changing variable has a declared range | No ranges, all programs |
|---|---|---|
| 1. No inputs | Always, `proof1` | Not for every program, `no_algorithm1` |
| 2. Known inputs | Always, `proof2` | Not for every program, `no_algorithm2` |
| 3. The range of inputs | Always, `proof3` and `proof3_ranges` | Not for every program, `no_algorithm3` |

Lean has checked all six. Both columns are about the same small language: exact integers, assignment, `if`, `while` and `return`, with the ranges present or absent. Inputs that are only read need no range for 1 and 2. For 3, the inputs to be searched need one too.

**Why ranges are enough.** Three variables with 10 values each can form only 1,000 states. A loop that runs longer must repeat one, and the same state always does the same thing. So running each loop that long settles it. Question 3 then asks question 2 about each input. [Decide.lean](proof/Decide.lean) contains this machine and proves that it gives the right answer for every program with ranges. Here is a program that Lean also decides in that file:

```raptor
splithalt def slide(n: int[0..9]) -> int:
    var x: int[0..9] = n
    while x > 0:
        if x < 5:
            x = x - 1
        else:
            x = 5 + (x + 1) % 5
    return x
```

```text
DEPENDS ON THE INPUT · slide

Halts when n <= 4
  In the loop on line 3, x falls on every trip and has a floor, so the trips run out.
  Example: slide(0) returns 0.

Never halts when n >= 5
  At the loop on line 3, x >= 5 holds before the first trip, and each trip keeps it true. It rules out every exit.
  Example: slide(5).
```

**Why nothing is enough without them.** Suppose a perfect machine existed. Write a second program that asks it about itself and does the opposite. Whatever the machine answered is then wrong. Turing proved this in 1936. [Limits.lean](proof/Limits.lean) builds that second program in Raptor. [Turing.lean](proof/Turing.lean) proves that Raptor can compute everything a Turing machine can, so the limit holds for every algorithm in every language. No amount of cleverness or computing time removes it.

## Ranges can be predicted, up to a point

**When a run has a range, the machine finds it.** It guesses that all numbers stay between -k and k, checks the guess, and tries a larger k if it fails. [Predict.lean](proof/Predict.lean) proves that its answers are never wrong (`hunt_right`) and that it always answers when any range exists (`hunt_finds`). A run that halts always has one. So every run without declared ranges is one of three kinds (`three_kinds`):

| The run | The machine |
|---|---|
| Halts | Always finds out |
| Runs forever within some range | Always finds out |
| Runs forever and passes every range | Finds out in many cases, but not in all |

**Many growing runs can be settled too.** A run that comes back shifted by a fixed step, with every decision unchanged, goes on forever. `straight_loops` proves that this settles every loop of this shape, for every integer input and any number of variables:

```text
while TEST:
    x = x + STEP      a STEP uses only things the loop does not change
    y = y + STEP      TEST compares sums, with and, or and not
```

For the loop `while x < c: x = x + d` and the five other comparisons, Decide.lean also gives the exact halting inputs among all integers. With `!=`, it halts when `x` equals `c`, or when `d` points towards `c` and divides the distance.

**No predictor works for every program.** Give one the job of saying how large the answer of a program can get. Then write a program that asks it about itself and returns one more than it said. That program halts, and the prediction was too small. `no_predictor` in [Turing.lean](proof/Turing.lean) proves that such a program exists for every computable predictor. So prediction can be extended again and again, but never completed.

**What `raptor halt` does.** For one integer input, it runs small inputs, guesses which ranges and remainders halt, and then proves the guess for every integer. It follows whole classes of inputs at once, such as all odd numbers above 3. A class is settled when it returns, when it leads to a smaller number of the same set (`smaller_halts`), or when a set leads only to itself (`closed_never`). A wrong guess fails the proof.

```raptor
splithalt def hop(a: int) -> int:
    if a % 4 == 0:
        return a
    return hop(a + 2)
```

```text
DEPENDS ON THE INPUT · hop

Halts when a leaves 0 when divided by 4
  At most one trip can run in the recursion.
  Example: hop(0) returns 0.

Halts when a leaves 2 when divided by 4
  At most two trips can run in the recursion.
  Example: hop(2) returns 4.

Never halts when a leaves 1 when divided by 4
  In the recursion, a == the first a + 2 * trips holds before the first trip, and each trip keeps it true. Because a leaves 1 when divided by 4, it rules out every exit.
  Example: hop(1).

Never halts when a leaves 3 when divided by 4
  In the recursion, a == the first a + 2 * trips holds before the first trip, and each trip keeps it true. Because a leaves 3 when divided by 4, it rules out every exit.
  Example: hop(3).
```

Loops and calls that divide and multiply, such as `x / 2` and `x + 1`, need no guess. `theory.js` follows every class of remainders until it falls below where it began (`descent` in [Theory.lean](proof/Theory.lean)):

```raptor
halt def hop(a: int) -> int:
    if a % 2 == 0:
        return a
    if a % 3 == 1:
        return hop(a + 1)
    return hop(a / 2)
```

```text
HALTS · hop

Halts for every admitted input
  In the recursion, a falls below where it was within one call, whatever a % 6 is. The least a without an end would lead to a smaller one, so there is none.
  Example: hop(0) returns 0.
```

## Up and then down

```raptor
halt def ball(height: int, speed: int) -> int:
    var h = height
    var v = speed
    var t = 0
    while h > 0:
        h = h + v
        v = v - 10
        t += 1
    return t
```

Nothing falls on every trip here except `v`, and `v` has no floor. But `v` gets below 0 at some time and stays there, and from then on `h` falls:

```text
HALTS · ball

Halts for every admitted input
  In the loop on line 5, v <= -1 holds after some time and stays true, because each trip gets closer to it. From then on h falls on every trip and has a floor, so the trips run out.
  Example: ball(0, 0) returns 0.
```

`phases` in [Theory.lean](proof/Theory.lean) proves the rule. `cost` counts these trips as well: O(speed + sqrt(height)).

## Two inputs

The answer for two inputs is a region of the plane, such as all pairs with `a >= 1` and `b <= -1`. No range is needed here either. `raptor halt` works in four steps:

1. **Guess.** It runs small pairs and learns a few questions that separate the halting ones, such as `a - b >= 1` or `a - b is even`.
2. **Prove "never".** The states in such a region lead only to states that also never return (`closed_never`).
3. **Prove "halts".** Some quantity with a floor gets smaller every few trips. It can also be two quantities in order, where the second may jump whenever the first gets smaller (`two_ranks` in [Pairs.lean](proof/Pairs.lean)).
4. **Repair.** When a proof fails, it runs states from the place where it failed and learns again.

```raptor
splithalt def chase(a: int, b: int) -> int:
    var x: int = a
    while x != b:
        if x > b:
            x -= 2
        else:
            x += 2
    return x
```

```text
DEPENDS ON THE INPUT · chase

Halts when a - b is even   (guessed from small inputs, then proved)
  On every trip the run returns, or the distance between x and b gets smaller. It has a floor and cannot get smaller forever.
  Example: chase(0, 0) returns 0.

Never halts when a - b is odd   (guessed from small inputs, then proved)
  From these inputs, the trips lead only to states of a few kinds. Each kind leads only to those kinds again, and none of them returns.
  Example: chase(0, 1).
```

The same method covers a function that calls itself twice, such as `f(a - 1, b) + f(a, b - 1)`. All the calls must halt for a "halts". One call that never returns is enough for a "never".

Lean also proves two complete answers for all pairs of integers. Take a loop that counts `x` down from `a` and, on each trip, counts from `b` down to exactly 0. It halts exactly when `a <= 0` or `b >= 0` (`nested_exact`). The greatest common divisor by subtraction halts exactly when the inputs are equal or both at least 1 (`gcd_exact`). `raptor halt` prints the same conditions.

## Any number of inputs

Three inputs or thirty work the same way. The machine never tries all combinations of signs, which would double with each input. When a test asks about `a + b + c + d`, it treats that sum as one new number and splits only that.

```raptor
splithalt def drain(a: int, b: int, c: int, d: int) -> int:
    var left: int = a + b + c + d
    while left != 0:
        left -= 1
    return left
```

```text
DEPENDS ON THE INPUT · drain

Halts when a + b + c + d >= 0   (guessed from small inputs, then proved)
  On every trip the run returns, or left gets smaller. It has a floor and cannot get smaller forever.
  Example: drain(0, 0, 0, 0) returns 0.

Never halts when a + b + c + d <= -1   (guessed from small inputs, then proved)
  From these inputs, the trips lead only to states of a few kinds. Each kind leads only to those kinds again, and none of them returns.
  Example: drain(0, 0, 0, -1).
```

Lean proves this answer for every number of inputs at once: the loop on the sum of `n` integers halts exactly when the sum is at least 0, whatever `n` is (`sum_exact` in [Endless.lean](proof/Endless.lean)). `raptor halt` gives the same answer for 40 inputs in about 5 seconds.

The language takes up to 64 inputs, up from eight. A certified assembly build still takes eight.

## Input that never ends

A program can also read a stream with `read_byte()`. The machine treats the stream as endless. Each read gives any byte, the end of the file or an error, and there is always a next read. The end of the file does not have to be the last answer, because a terminal can send more after it.

The machine asks two questions, for all integer inputs at once:

| Question | Yes means | No means |
|---|---|---|
| Does **every** stream halt? | The program halts. | Some stream runs forever. |
| Does **some** stream halt? | One stream that halts is shown. | The program never halts. |

If the first answer is no and the second is yes, **the stream decides**.

```raptor
splithalt def lines(n: int) -> int:
    var left: int = n
    while left > 0:
        match read_byte():
            ok(b):
                if b == 10:
                    left -= 1
            err(EndOfFileError):
                return left
            err(ReadError):
                return -1
    return left
```

```text
DEPENDS ON THE INPUT · lines

Halts when n <= 0   (guessed from small inputs, then proved)
  Every one of them returns. Whole classes of them were followed together, and each returns within 1 trip. Every byte, the end of the file and a read error were followed.
  Example: lines(0).

The stream decides when n >= 1   (guessed from small inputs, then proved)
  From each of these inputs, some answers of read_byte() lead to a return, and others keep the run going forever.
  Example: lines(1) halts if it reads: end of file.
  Example: lines(1) runs forever if it reads: 0 again and again.
```

To claim something about every stream, the machine follows all answers of each read, with the byte as one more unknown number. To claim that some stream exists, it has to find the answers. A quantity must still fall, or a set of states must still lead back to itself. [Endless.lean](proof/Endless.lean) proves the four rules (`every_stream`, `some_stream`, `some_forever`, `no_stream`) for a loop that reads once per trip, and the full answer for a loop like the one above (`lines_every`, `lines_some`).

Two limits: a claim about every stream does not use that a byte is at most 255, so a program that depends on it can stay unknown. Files, the clock and other services are not covered.

## What it still cannot do

**The catch.** "Always" is not "soon". Two 64-bit variables have about 10^38 states. `raptor halt` tries every input of a program with ranges when there are at most 4,096 of them, and spends at most 3 million trips in total. It gives up on patterns that are not made of bounds and remainders, such as the powers of 3 for `while x != 3: x = x / 3`. It also gives up on `while y != 3: y = y + x`, which halts when `x` divides the distance to 3. In all these cases it can still say "unknown".

## Why "unknown" stays

The [Collatz example](../examples/halting/collatz.rap) declares `somehalt` for inputs through 100. A proof for this subset says nothing about every larger input.

The analysis can miss a terminating program. It searches for patterns in linear conditions, sums, remainders and products and limits the number of input splits.

## What to trust

- **The rules are proved.** [Halting.lean](proof/Halting.lean) proves that a lasting condition, a repeated state and a falling quantity each settle the question, that following one call at a time is enough for `fib(n - 1) + fib(n - 2)`, and that no perfect machine exists for a step function given in the abstract. [Decide.lean](proof/Decide.lean), [Predict.lean](proof/Predict.lean), [Pairs.lean](proof/Pairs.lean), [Endless.lean](proof/Endless.lean), [Limits.lean](proof/Limits.lean) and [Turing.lean](proof/Turing.lean) prove the results above for a model of the language itself. [Relations.lean](proof/Relations.lean) covers several quantities in order. [Calls.lean](proof/Calls.lean) covers recursion of any shape: why a guessed promise about results holds (`promise`), why falling calls run out (`falls`, `list_wf`), why a case that must call itself never returns (`same_case`), what a `splithalt` condition says (`split_exact`), why calls may not leave the case (`leaving`), and why a trip that clears its own test needs no measure (`last_trip`).
- The [termination tests](tests/halting.js) and [keyword tests](tests/keywords.js) exercise the implementation. The Lean results apply to the models they specify. The parser, matching logic, code generator and runtime require separate validation.

- **"Halts" means in finitely many steps.** It does not promise that the answer comes soon or that memory is enough. A stopping proof for `x` counting down from 10^30 is still correct.
- **`print`** counts as progress, not as an exit.

## Check the proofs yourself

Use [Lean](https://lean-lang.org) 4.33.1 for this suite. Run the following command from the repository root.

```bash
certified/proof/check.sh
```

The script checks the Lean modules listed in [check.sh](proof/check.sh) and inspects their reported axioms. For `Turing.lean`, supply a built copy of Mathlib v4.33.1.

```bash
certified/proof/check.sh path/to/mathlib4
```
