# Time and space

Raptor looks for upper and lower bounds on steps and working storage. A matching pair gives a tight asymptotic bound, written Θ. A program may receive only one bound or no useful bound. Save the following function as `pairs.rap` to try the analysis.

```raptor
def pairs(n: int) -> int:
    var count = 0
    for i in range(n):
        for j in range(i):
            count += 1
    return count
```

```text
$ node certified/src/raptor cost pairs.rap
pairs(n)
  time    Θ(n^2)
          at most  6 n^2 + 7 n + 5 steps for every input
          at least 2.49 n^2 + n + 7.49 steps when n >= 64
  space   Θ(1)
          at most  5 words for every input
  length  time Θ(2^(2 digits(n)))
  why     The loop on line 3 runs at most n times.
          The loop on line 4 runs at most n times in each trip of the loop around it.
```

## It all depends on the length of the input

The first lines speak of the value of `n`. The `length` line speaks of how long the input is when you write it down: `digits(n)` binary digits for a number, `len(xs)` elements for an array. That is the size that complexity theory uses, and the two can be far apart. Trial division takes `Θ(sqrt(n))` steps. For a number with `d` digits that is `Θ(2^(d / 2))`, which is exponential. Euclid's algorithm takes `Θ(digits(a) + digits(b))`, which is linear.

## Numbers instead of formulas

If every input has a range, the formula becomes a number. `raptor halt` prints it below the proof that the function halts, `raptor cost` prints it as `never more than`, and `raptor build` puts it into the receipt of the program:

```raptor
halt def pairs(n: int[0..1000]) -> int:
    var count = 0
    for i in range(n):
        for j in range(i):
            count += 1
    return count
```

```text
Proved for every admitted input
  Time    Θ(n^2), at most 6,007,005 steps
  Memory  Θ(1), at most 5 words (40 bytes)
```

No input from 0 to 1000 takes more than that. The tests run every input of small ranges and compare. Raptor also uses the ranges that it finds for the other numbers, so an array whose values stay below 1,000,000,007 counts one word for each. [A word](#what-is-a-step) is 8 bytes for inputs of up to 16 bits and four times as long as the input beyond that, so the bytes count what such a word could hold.

The cost model counts [source-level steps](#what-is-a-step) and logical working words. Native code, elapsed time and resident memory can differ substantially.

`raptor build` works on this proof while it compiles, and waits at most 10 seconds more. If the proof takes longer, the receipt says so, and the program is built all the same.

## When it depends on the input whether it stops

A limit for every input exists only if every input stops. If not, the [halting machine](HALTING.md) splits the inputs, and the limits are proved for those that stop:

```text
countdown(n)
  ends    when n >= 0
  time    Θ(n)
          at most  5 n + 4 steps when n >= 0
          at least 4 n + 4 steps when n >= 64
  space   Θ(1)
          at most  3 words when n >= 0
  never ends when n <= -1
```

If it cannot decide some inputs, it names them: `open when n >= 3` is the answer for the 3n + 1 loop.

## Claims

A claim is a promise that later changes have to keep. It goes in the header, and it has to be proved for every input. If the compiler finds no proof, the program does not compile.

<!-- accepted -->
```raptor
def search(lo: int, hi: int, target: int) -> int time O(log(hi - lo)) space O(1):
    require lo >= 0
    var low = lo
    var high = hi
    while low < high:
        let middle = (low + high) / 2
        if middle * middle < target:
            low = middle + 1
        else:
            high = middle
    return low
```

A claim that is too good is refused, and the message names the loops:

<!-- refused -->
```raptor
def pairs(n: int) -> int time O(n log n):
    var count = 0
    for i in range(n):
        for j in range(i):
            count += 1
    return count
```

```text
TimeBoundError at line 1 — No proof was found that pairs stays within O(n log n) time. The proved limit is
O(n^2), at most 6 n^2 + 7 n + 5 steps. The loop on line 3 runs at most n times. The loop on line 4 runs at
most n times in each trip of the loop around it.
```

A claim that is looser than needed is accepted, and the proof says what else holds: `Even O(n) is proved.`

## The report

`raptor cost FILE` shows the limits of every function. It then runs the function on larger and larger inputs and compares. `--json` after the file name prints data. `raptor check FILE` has the short form of the same limits under `growth`.

```text
merge_steps(lo, hi)
  time    Θ((hi - lo) log (hi - lo))   claimed O((hi - lo) log(hi - lo))
          at most  6 (hi - lo) log (hi - lo) + 110 (hi - lo) + 26 steps for every input
          at least 1.53 (hi - lo) log (hi - lo) steps when lo >= 1 and hi - lo >= 64
  space   Θ(log (hi - lo))   claimed O(log(hi - lo))
          at most  9 log (hi - lo) + 9 words for every input
          at least 1.03 log (hi - lo) words when lo >= 1 and hi - lo >= 64
  length  time Θ(2^digits(hi - lo) * digits(hi - lo)), space Θ(digits(hi - lo))
  why     The calls on line 62 go at most log (hi - lo) + 1 levels deep with 2 calls in each run.
          The loop on line 65 runs at most hi - lo times.
  real    Real runs grow as fast as this limit.
          9, 129: 7,614 steps, proved 1,293 to 18,266. 35 words, proved 7 to 72.
          0, 513: 38,982 steps, proved at most 87,236. 50 words, proved at most 99.
```

The `at least` line names the inputs that need that much. Sometimes they are special: trial division is slow `when n is prime`, and Euclid's algorithm is slow for inputs that are `built backwards`, such as neighbours in the Fibonacci numbers. Real runs outside of those inputs show only the upper limit.

All of these are proved with nothing written. They are in [classics.rap](../examples/cost/classics.rap) or in the tests for [upper](tests/cost.js) and [lower](tests/least.js) limits:

| Algorithm | Time | Space |
|---|---|---|
| Binary search | Θ(log n) | Θ(1) |
| Largest sum of neighbours (Kadane) | Θ(n) | Θ(1) |
| Greatest common divisor (Euclid) | Θ(log b) | Θ(1) |
| Trial division | Θ(sqrt(n)) | Θ(1) |
| Crossing out multiples, `n/1 + n/2 + n/3 + ...` | Θ(n log n) | Θ(1) |
| A stack that fills and empties | Θ(n) | Θ(1) |
| Merge sort, its calls and its loop | Θ(n log n) | Θ(log n) |
| Quicksort, its calls and its loop, for any pivot | Θ(n^2) | Θ(n) |
| A tree of calls with any split | Θ(n) | Θ(n) |
| Merging two arrays | Θ(len(xs) + len(ys)) | Θ(1) |
| Searching for a text in a text | Θ(len(p) * len(s)) | Θ(1) |
| Finding all prime factors | Θ(sqrt(n)) | Θ(1) |
| Shell sort's gaps, `n/2`, `n/4`, ... | Θ(n log n) | Θ(1) |
| Three calls on halves (Karatsuba) | Θ(n^1.585) | Θ(log n) |
| Seven calls on halves and a square (Strassen) | Θ(n^2.808) | Θ(log n) |
| Two calls on n - 1 | Θ(2^n) | Θ(n) |
| Factorial | Θ(n^2) | Θ(n) |
| Newton's square root | Θ(log n) | Θ(1) |
| Squaring a number until it reaches `n` | Θ(log log n) | Θ(1) |
| The same for each of 1 to `n` | Θ(n log log n) | Θ(1) |
| Counting the primes up to `n` by trial division | Θ(n^1.5 / log n) | Θ(1) |
| Adding up the least divisors of 2 to `n` | Θ(n^2 / log n) | Θ(1) |
| Adding up `gcd(n, i)` for all `i`, and Euler's totient | Θ(n log n) | Θ(1) |
| Pairs without a common divisor | Θ(n^2 log n) | Θ(1) |
| Binomial coefficients, `f(n - 1, k - 1) + f(n - 1, k)` | Θ(choose(n, k)) | Θ(n^2 / log n) |
| Paths in a grid, `f(a - 1, b) + f(a, b - 1)` | Θ(choose(a + b, a)) | Θ(a^2 / log a + b^2 / log b) |
| Edit distance by calls | Θ(runs(a, b)) | Θ(a + b) |
| `f(n / 2) + f(n - 1)` | Θ(runs(n)) | Θ(n log n) |
| A thrown ball, `h = h + v` and `v = v - 10` while `h > 0` | O(v + sqrt(h)) | Θ(1) |

## Calls without a formula

The calls of `f(n / 2) + f(n - 1)` grow faster than every power of `n` and slower than every `2^(e * n)`. No formula with powers, logs and exponentials fits. So Raptor names the number of calls itself: `runs(n)`. The report says how it is counted and how it grows, here as `n^Θ(log n)`. `runs(n)` is a number that Raptor can compute, so real runs are compared with it as with any other limit. Where the count has a known name, that name is used: `choose(n, k)` counts the ways to choose k of n things, and the calls are exactly `2 * choose(n, k) - 1`.

## What you can write

Put `time O(...)`, `space O(...)` or both at the end of the header, before the colon. The words are not reserved, so a variable can still be called `time`.

| | |
|---|---|
| `n`, `n^2`, `n^1.5`, `n^(1/3)`, `2^n` | an integer input, powers and exponentials. `**` works like `^` |
| `log n`, `log(n)^2`, `sqrt(n)` | the number of binary digits, its powers, and the square root |
| `log log n` | the digits of the number of digits. It is the smallest of the logs |
| `len(xs)`, `largest(xs)` | the length of an array or text, and the size of its largest number |
| `hi - lo` | the difference of two inputs, or 1 if it is smaller |
| `n log n`, `n * m`, `n + m`, `n^2 / log n` | products, sums, and division by a log |

The size of an input `n` is `max(1, |n|)`. A claim is an upper limit. It has to hold for all inputs with one constant factor. There is no "for large enough n", which is unclear as soon as there are two inputs.

A time claim also says that the function halts. A `nohalt`, `somehalt` or `splithalt` function cannot make one.

## What is a step?

One operation on numbers that fit a word. Each trip of a loop, each call and each index costs a step too. A word has 64 bits, or four times the bits of the largest input if that is more.

Raptor's `int` can grow without a limit, so longer numbers cost more: an addition takes one step for each word, a multiplication one for each pair of words. That is why this is not O(n):

<!-- accepted -->
```raptor
def power_of_two(n: int) -> int time O(n^2) space O(n):
    var x = 1
    for i in range(n):
        x = x * 2
    return x
```

The exact answer is `Θ(n^2 / log n)` steps and `Θ(n / log n)` words. The log is there because the words get longer with the input.

Memory is counted in words: numbers, arrays and open calls. The inputs are not counted. An array of a fixed size is a constant, however large it is.

Use these counts to compare how algorithms scale. Measure native timings separately on each target.

## Loops that divide and multiply

`x / 2` for even numbers and `3 * x + 1` for odd ones: what such a loop does depends on remainders of `x`. Raptor follows whole classes of numbers at once, such as all `x = 12 * q + 7`. As long as they all take the same way, their numbers stay a formula in `q`. Each class ends in one of these ways:

- It falls below where it began. If all classes do, every number ends. The least one that does not end would lead to a smaller one, and there is none. This also gives the number of trips.
- It comes back to a class that is known, with a number that is no smaller. Then it never ends.
- The remainder is not enough to say. Then the class is split into smaller ones.

If no class is left, the loop is decided for every input, and `raptor cost` says how:

```text
  proved    Every n is decided, by following whole classes of remainders. A run that ends takes at most 2 *
            digits(x) + 2 trips.
  proved    It never ends once x is an even number from 2 up: x comes back to the same remainder and is no
            smaller then.
```

`halt def` accepts a loop where this shows that every input ends.

## One answer for each group of inputs

Often a program ends for some inputs and not for others. Then each group gets its own limits. Take two numbers that walk toward each other by one step each:

```text
f(n)
  ends    when n >= 0 and n is even
  time    Θ(n)
          at most  6 n + 5 steps when n >= 0 and n is even
          at least 2.49 n + 5 steps when n >= 64
  space   Θ(1)
          at most  3 words when n >= 0 and n is even
  never ends when n <= -1
  never ends when n is odd
```

Some of the ways to get there:

- **A trap.** Raptor looks at runs that go on and guesses a condition that holds in all of them, such as `x < y`. It proves that nothing leads out of it, and that every other run ends within a limit. So every run ends or is lost by then.
- **A few inputs.** If only `n = 0` and `n = 1` end, both are run.
- **All large inputs alike.** Every `n >= 64` may take the same way through a program, because no test comes near a number that large. Then one run speaks for all of them. The inputs below are run one by one.
- **Several rounds together.** `x - 3` for even numbers and `x / 2` for odd ones takes away only 3 in one round, which would give O(n). After two rounds half is gone, so it is Θ(log n).

## Open problems

Nobody knows whether the 3n + 1 loop ends for every input. No compiler can settle that by trying harder. But "unknown" is not all there is to say. For a loop without a limit, `raptor cost` prints what is known, and how well:

| Word | What it is worth |
|---|---|
| `unsolved` | This is a known open problem, and which one |
| `known` | A result from the literature |
| `proved` | Raptor proved it. For 3n + 1: 96.8% of all numbers fall below where they began within 26 trips, and any number that does not end leaves one of 2,114 remainders out of 65,536 |
| `checked` | It was run. For 3n + 1: every `n` up to 1,000,000 ends |
| `expected` | A trip multiplies `x` by 0.909 on average, so runs should end. That is no proof |
| `cost` | The time and space by the number of trips: `5 trips(3)^2 + 21 trips(3) + 7` steps at most, whatever `trips(3)` is |

Twin primes, Sophie Germain primes, perfect numbers, primes of the form `n^2 + 1`, Mersenne primes and Fermat primes are recognised by the first numbers that a search finds. `halt def` still refuses all of these, because nobody can prove them.

## How it is proved

1. **Loops.** The prover looks for a quantity that every trip lowers. If a trip takes away at least `d`, there are at most `m / d` trips. If it leaves half or two thirds, the number of trips is logarithmic. If a square stays below `n`, it is a root. Some loops have trips of several kinds: one kind halves `x`, and another raises `d` while `d * d` stays below it. Then each kind gets a limit of its own, and they are added.
2. **Loops inside loops.** Often the inner loop cannot start over each time. The prover then looks for a quantity that pays for all inner trips together. This is what makes the stack O(n).
3. **Calls.** Each call is followed with the sizes that its arguments really have.
4. **Recursion.** The prover asks how the calls of one run divide its share of the work. If they get no more than the whole, each level costs the same or less. If the levels grow or shrink, their sum is a geometric one. This is the Master Theorem, and it also covers uneven parts.
5. **The claim.** Every term of the proved formula has to stay below a fixed multiple of the claim.

A lower limit needs inputs that really take that long. The prover follows the program with a whole family of inputs at once, such as every `n >= 64`:

1. **Families.** All large inputs, a large gap between two of them, one input fixed and the others large, prime numbers, arrays that rise, fall or hold zeros or ones, a pattern that differs only at its end, inputs that keep a test true in every call, and inputs that are built backwards from the end of the loop. For quicksort it is a number that every size divides, so that each split is as uneven as it can be. A branch is taken only if the whole family takes it. If it is open, the cheaper side counts.
2. **Loops.** The number of trips is limited from below: a loop that lowers `n` by at most `d` takes at least `n / d` trips. Where the steps vary, a trip that gets far has to cost as much. Then the trips are added up, so `1 + 2 + ... + n` counts as half a square.
3. **Recursion.** The calls of one run are followed down to the smallest size, and the same sums decide.
4. **More than one term.** For `Θ(log a + log b)` one family may reach the first term and another the second.

[Cost.lean](proof/Cost.lean) proves the rules for upper limits and [Least.lean](proof/Least.lean) those for lower limits. [Theory.lean](proof/Theory.lean) proves the rules for remainders, Newton's root, Euclid's algorithm, `choose`, `runs` and loops that rise and then fall. [Decided.lean](proof/Decided.lean) proves the rules for traps, for inputs that go the same way, for squares and for log log n. [Primes.lean](proof/Primes.lean) proves what the rules need to know about primes: Chebyshev's limits for how many there are, from both sides, and Bertrand's theorem that one lies between `m` and `2 * m`. None has axioms of their own. The [cost tests](tests/cost.js) exercise the implementation that applies these rules. The Lean proofs cover the mathematical models.

## Limits

- No tool can do this for every program, because no tool can decide for every program whether it stops. Raptor then says what it did prove: `O(n^2), and at least Ω(n log n)`, or that it found no limit.
- The two sides do not always meet. Of the programs we tried, these stay open:
  - A loop whose number of trips is given by calls inside it, such as the Catalan numbers.
  - The search for the next prime. It gets O(n^1.5) and no lower limit. The true gaps between primes are an open problem.
  - Loops with two numbers that halve and grow at once. They get an upper limit, and often no lower one.
- `O(...)` with nothing after it means that no useful lower limit was found.
- Θ says that some inputs of every large size take that long, not that all of them do. The `when` part says which.
- Exponents such as `log2(3) = 1.585` are compared to about nine decimals.
- A log log comes only from numbers that are squared in every trip. The other well-known source is the sum of `n / p` over all primes `p`, as in the sieve of Eratosthenes. It gets O(n log n), which is true but not the best limit.
- Parallel loops, and records in `raptor cost` runs, are not covered yet.
