# Arithmetic, bounds and error checks

Raptor checks division, indexing, range conversions and collection operations. If the checker cannot establish the required conditions, it asks for a guard, a narrower contract or explicit error handling. These diagnostics cover the supported operations. [Proof coverage](SOUNDNESS.md) describes what Lean verifies independently.

For each such operation, the compiler gives one of three answers:

| | Never bad | Always bad | It depends on the input |
|---|---|---|---|
| `a / b` and `a % b` | `b` IS NOT ZERO | `b` IS ZERO | `b` MAY BE ZERO, and it says when |
| `xs[i]` and `replace(xs, i, v)` | IN BOUNDS | OUT OF BOUNDS | MAY BE OUT OF BOUNDS, and it says when |
| [Storing in a range](#overflow-and-underflow), such as `u8` | CANNOT OVERFLOW | OVERFLOWS | MAY OVERFLOW, and it says when |
| The same, below the range | CANNOT UNDERFLOW | UNDERFLOWS | MAY UNDERFLOW, and it says when |
| [`pop(xs)`](#lists) | IS NOT EMPTY | IS EMPTY | MAY BE EMPTY, and it says when |
| [`append(xs, v)`](#lists) | HAS ROOM | IS FULL | MAY BE FULL, and it says when |
| [Arithmetic on a Rust number](#rust-numbers), which wraps around and needs no proof | NEVER WRAPS | ALWAYS WRAPS | MAY WRAP, and it says when |
| A call to a function with `require` | MEETS THE REQUIREMENT | BREAKS THE REQUIREMENT | MAY BREAK THE REQUIREMENT, and it says when |
| The compiler | Accepts it | Refuses it | Refuses it, and suggests a repair |

The fourth answer, UNKNOWN, means that no proof was found. It is refused too, unless the program handles the bad case. It cannot be avoided completely, because [no method can always tell](#can-we-always-tell).

<!-- refused -->
```raptor
def share(total: int, people: int) -> int:
    return total / (people - 3)
```

```text
DivideByZeroError at line 2 — The divisor may be zero. Require nonzero int or handle zero before division. This happens when people == 3, for example in share(0, 3).
```

Save the program as `share.rap` and run `node certified/src/raptor safe share.rap` to inspect the checks.

```text
SAFE FOR SOME INPUTS · share

  MAY BE ZERO · line 2 · total / (people - 3)
    It is zero in share(0, 3), and not in share(0, 0).

Unsafe when people == 3
  Every run comes to a zero divisor or a bad index.
  Example: share(0, 3) divides by zero in total / (people - 3) on line 2.

Safe when people != 3
  No possible path leads to a zero divisor or a bad index.
  Example: share(0, 0) returns 0.

Refused. The compiler accepts share only when every division and index is proved safe or handled.
It accepts each of these:
  require people != 3   Every caller proves it.
  -> Result[int]   The caller handles the error.
  if or match in the function   It handles the bad value itself.
```

`raptor safe FILE ARGS` answers for one input, and `--json` gives data.

## Five ways to repair it

| | Who deals with the bad value | Accepted inputs |
|---|---|---|
| [`if`](#if) | The function | All |
| [`match`](#match) | The function | All |
| [`-> Result[int]`](#a-result) | Its caller | All |
| [`nonzero int`, or a range such as `int[0..7]`](#nonzero-int-and-ranges) | Its caller, before the call | The good ones |
| [`require`](#require) | Its caller, before the call | The good ones |

### `if`

<!-- accepted -->
```raptor
def mean(total: int, count: int) -> int:
    if count == 0:
        return 0
    return total / count
```

### `match`

It handles the operation, so the condition does not have to be written. It works for reading an index too:

<!-- accepted -->
```raptor
def mean(total: int, count: int) -> int:
    match total / count:
        ok(value):
            return value
        err(DivideByZeroError):
            return 0
```

### A `Result`

The function returns the number or the error. `return total / count` hands the error over by itself. Inside a longer expression, `?` after the operation does it:

<!-- accepted -->
```raptor
def mean(total: int, count: int) -> Result[int]:
    return total / count

def rounded(total: int, count: int) -> Result[int]:
    return (total / count)? + 1

def report(total: int, count: int) -> int:
    match rounded(total, count):
        ok(value):
            return value
        err(DivideByZeroError):
            return 0
```

The caller has to do something with the error: `match`, or `?` to pass it on. Forgetting it is refused:

<!-- refused -->
```raptor
def mean(total: int, count: int) -> Result[int]:
    return total / count

def report(total: int, count: int) -> int:
    return mean(total, count)
```

```text
DivideByZeroError at line 5 — mean may return an error. Handle it with match, or pass it on with ? from a function that returns a Result.
```

A `Result` also helps when the machine finds no answer. It covers divisions, remainders, reading an index, `pop`, and storing in a range. Writing to `a[i]`, `append`, or using a grid needs `if`, a range or `require`. `raptor safe` says when the caller gets the error:

```text
SAFE · mean

  HANDLED · line 2 · total / count
    The caller gets DivideByZeroError as a Result when count == 0, for example for mean(0, 0).
```

### `nonzero int` and ranges

The promise is part of the type, so the bad value cannot arrive. Every caller has to prove it:

<!-- accepted -->
```raptor
def mean(total: int, count: nonzero int) -> int:
    return total / count

def pick(week: int[=7], day: int[0..6]) -> int:
    return week[day]

def report(total: int, count: int) -> int:
    if count == 0:
        return 0
    return mean(total, count)
```

<!-- refused -->
```raptor
def mean(total: int, count: nonzero int) -> int:
    return total / count

def report(total: int, count: int) -> int:
    return mean(total, count)
```

### `require`

It says the same as a type and more, such as `people != 3` or a relation between two inputs:

<!-- accepted -->
```raptor
def share(total: int, people: int) -> int:
    require people != 3
    return total / (people - 3)

def pick(xs: int[8], i: int) -> int:
    require i >= 0 and i < len(xs)
    return xs[i]

def report(total: int, people: int) -> int:
    if people == 3:
        return 0
    return share(total, people)
```

So safety covers every function that is called, at any depth. For the function that starts the program, types and requirements are checked when the input arrives, before anything runs. A `Result` of that function is reported as an error, and the exit code says so.

`raptor safe` suggests the types, requirements and `Result` that fit. It compiles each repaired function first and shows only the ones that work. If a repair leaves out some inputs that are safe as well, it says so.

[The keywords about halting](HALTING.md) change nothing here. A function has to be safe under each of them.

## Overflow and underflow

A plain `int` has no limits, so it cannot overflow. It gets larger when it has to. A range has limits. You can write one as `int[0..100]`, or use a name:

| Name | Range |
|---|---|
| `u8`, `u16`, `u32`, `u64`, `u128` | From 0 to 255, and so on |
| `i8`, `i16`, `i32`, `i64`, `i128` | From -128 to 127, and so on |

Only a value that is **stored** has to fit: in a variable, an argument, a field, or the value that a function returns. What is worked out on the way is exact. So the middle of two numbers, a well-known overflow in other languages, is simply right:

<!-- accepted -->
```raptor
def middle(a: i32, b: i32) -> i32:
    return (a + b) / 2
```

This one can overflow, so it is refused:

<!-- refused -->
```raptor
def add(a: u8, b: u8) -> u8:
    return a + b
```

```text
RangeError at line 2 — Cannot establish the input range for add. It may be above 255. This happens when a + b >= 256, for example in add(1, 255).
```

`raptor safe` offers `require a + b <= 255`, a `Result`, or the nearest value that fits, `return min(a + b, 255)`. With a `Result`, the error is `OverflowError` above the range and `UnderflowError` below it:

<!-- accepted -->
```raptor
def add(a: u8, b: u8) -> Result[u8]:
    return a + b

def percent(part: int, whole: int) -> Result[int]:
    let p: int[0..100] = (part * 100 / whole)?
    return p

def less(a: u8, b: u8) -> u8:
    match a - b:
        ok(value: u8):
            return value
        err(UnderflowError):
            return 0
```

`(…)?` around a value passes on the error of its last operation, here the division, and also a result that does not fit. An operation further inside needs its own `?`, as in `(xs[i]? * 2)?`. `ok(value: u8)` gives the range to a `match`. Here too, a forgotten error is refused.

## Rust numbers

Numbers from Rust are **wrap**: they wrap around, exactly as in a Rust release build. Bring them in at the top of the file:

<!-- accepted -->
```raptor
from rust import u8, u32

def next(tick: u8) -> u8:
    return tick + 1          # 255 + 1 is 0

def hash(h: u32, byte: u8) -> u32:
    return h * 33 + byte     # wraps at 32 bits
```

There are four ways to treat a number at the end of its range. Pick one for the whole file in the import, or for one place in its type:

| Word | What the number does there | In Rust | 250 + 10 as a `u8` |
|---|---|---|---|
| `wrap` | Goes around to the other end | `wrapping_add`, and `+` in a release build | 4 |
| `clamp` | Stops at the end | `saturating_add` | 255 |
| `unlim` | Keeps going, because it has no limit | A big integer from a crate | 260 |
| `fit` | Never gets there: a value that is stored is proved to fit, or the program does not compile | Nothing like it | Refused |

Raptor's own numbers need no word. An `int` is `unlim`, like the one in Python. A `u8` or `int[0..100]` that is not imported is `fit`.

<!-- accepted -->
```raptor
from rust import u8, fit u16, clamp i16 as sample, unlim u32

def example(a: u8, b: fit u8, loud: sample, port: u16) -> int:
    print(a + 1)                  # wrap: wraps at 256
    print(b + 1)                  # fit: exact, up to 256
    print(loud * 4)               # clamp: stays between -32768 and 32767
    let left: clamp u8 = a - 10   # one place of its own kind
    var total: u32 = 4294967295
    total += 1                    # unlim: 4294967296
    return left + port + total

def minutes(now: wrap int[0..59], more: int) -> wrap int[0..59]:
    return now + more             # wrap and clamp work on any range

def percent(x: int) -> clamp int[0..100]:
    return x
```

An `unlim u8` is the same as an `int`. It forgets the size, so it can hold any integer and has no `u8.MAX`. The sum of two `fit` numbers is exact too. Only where it is stored does it have to fit.

`usize` and `isize` need the import, or a word in front, and have 64 bits. A plain `int` has no size, so `wrap int` is refused.

### The error instead

Like any other operation, a wrapping one can hand over an error. Inside `(…)?` or in a `match` with an arm for `OverflowError` or `UnderflowError`, the value is exact and is then checked once. In Rust that is `checked_add` and `try_from`:

<!-- accepted -->
```raptor
from rust import u8

def add(a: u8, b: u8) -> Result[u8]:
    return (a + b)?

def narrow(x: int) -> Result[u8]:
    let small = u8(x)?
    return small

def sum(a: u8, b: u8) -> u8:
    match a + b:
        ok(value):
            return value
        err(OverflowError):
            return 255
```

### Change one into another

| Write | Meaning |
|---|---|
| `u8(x)` | `x` as this type, in its own way. For an imported `u8` it wraps, as `x as u8` does in Rust. |
| `wrap u8(x)`, `clamp u8(x)`, `fit u8(x)` | The same in the way you name |
| `u8(x)?` | `x`, or an error if it does not fit |
| `int(x)`, `unlim u8(x)` | The same value without a limit, which is exact from then on |
| `u8.MAX`, `u8.MIN` | The ends of the type |

### Which operations wrap

`a + b` wraps if both sides are of the same wrapping type, or if one is a number such as `1` that fits it. The result has that type again, so `(a + b) / 2` wraps before it divides, as in Rust. Everything else is exact: Rust refuses `a + b` for a `u8` and an `i32`, and Raptor gives the true sum. Storing a value in a wrapping variable wraps it.

Only the size is dealt with. A divisor still has to be nonzero and an index still has to be inside, also after it wrapped.

### Constants from a Rust file

<!-- file -->
```raptor
from rust import u32
from "hash.rs" import START, FACTOR, unlim MAX_LEN as longest
```

This reads `pub const START: u32 = 5381;` and the others from `hash.rs`, next to the Raptor file. A constant keeps its Rust type, and is `wrap` unless you say otherwise. The value may use numbers, other constants, `u32::MAX` and `+ - * / % << >> & | ^ !`. Anything else, such as a call to a `const fn`, is refused and never guessed. `certified/src/raptor` reads such files. For the main `./raptor` command, write the numbers in first with `certified/src/raptor inline FILE > whole.rap`. Functions are not imported. A complete program is in [examples/numbers](../examples/numbers/hash.rap).

### Does it ever wrap?

`raptor safe` answers for each operation, with the inputs:

```text
  MAY WRAP · line 4 · tick + 1 as u8
    It wraps around when tick >= 255, for example for next(255).
```

The compiler asks the same question. Where the answer is never, it leaves the wrap out. A loop that counts with a `u32` is then an ordinary loop, so `halt def` works, and it costs nothing. If a counter could wrap around and start again, the program may never end, and `halt def` is refused. A loop on a large type that ends only because its counter goes all the way around is refused as well, because no proof is found. A plain `def` accepts it.

[Numbers.lean](proof/Numbers.lean) proves the rules:

| Theorem | It says |
|---|---|
| `written`, `written_unknown` | The arithmetic that the compiler writes for a wrap gives the wrapped number. |
| `u_add`, `u_sub`, `u_mul`, `i_add`, `i_sub`, `i_mul` | That number is the one of machine arithmetic, without a sign and in two's complement, for every width. |
| `wrap_add`, `wrap_sub`, `wrap_mul` | Wrapping after each step or once at the end gives the same. |
| `quotient_differs` | For a division it does not, so each step wraps. |
| `calm_loop`, `calm_first` | A wrap that never does anything can be left out, in a loop of any length. |
| `clamp_nearest` | No value that fits is nearer than the clamped one. |

## Smart ints

Nobody has to write a range. The compiler works out the smallest and the largest value that each number can ever have, and how much space that needs. `raptor smart FILE` shows it:

<!-- accepted -->
```raptor
def digits(n: int[0..999999]) -> int:
    var left = n
    var sum = 0
    var steps = 0
    while left > 0:
        sum += left % 10
        left = left / 10
        steps += 1
    return sum
```

```text
line   number             range          space
1      n                  0 to 999,999   20 bits · u32   given
1      result of digits   0 to 54        6 bits · u8     exact, digits(0) and digits(999999)
2      left               0 to 999,999   20 bits · u32   exact, digits(999999)
3      sum                0 to 54        6 bits · u8     exact, digits(999999)
4      steps              0 to 6         3 bits · u8     exact, digits(999999)
```

**Exact** means that both ends are proved and also reached, for the inputs shown. No smaller range is possible. **Proved** means that nothing goes past the range, but no run was found that gets there, so the true range may be smaller. For the count of primes up to 1000, for example, the compiler proves 0 to 999. The real maximum is 168.

`--write` prints the program with its ranges written in, and `--json` prints data.

**Space.** `raptor preview-native` uses this by itself. An array is kept in the smallest machine type that holds its elements: an array of zeros and ones takes one byte for each element instead of eight. A single number stays in a register of 64 bits, where a smaller type would save nothing. An array that the caller passes in, or that is passed on to another function, does not change.

**When a range has to be there**, write `smart int`:

<!-- accepted -->
```raptor
def main(n: int[0..100]) -> int:
    var total: smart int = 0     # 0 to 4950
    for i in range(n):
        total += i
    return total
```

Then a program without a limit is refused, and the message says what to change:

<!-- refused -->
```raptor
def main(n: int) -> int:
    var total: smart int = 0
    for i in range(n):
        total += i
    return total
```

`smart int` works for variables, results, arrays and lists. It does not work for an input, because the caller chooses that one. Write the range of an input yourself.

**How it is found.** Two methods look for limits, and a third step finds out whether they are exact:

1. The prover searches for the tightest limits that follow from the relations between the variables.
2. A second method follows the program with ranges instead of numbers, trip by trip. For a long loop it asks how far one trip can move a number and how many trips there can be.
3. Real runs show which values are reached.

The ranges are then written into the program and checked again like ranges that you wrote. So a wrong guess cannot get through: the checker refuses it.

It does not always succeed. A number that depends on an input without a range usually has no limit, and `raptor smart` then says so. A plain `int` still works as before: it grows as needed.

[Smart.lean](proof/Smart.lean) proves the rules: `total` and `trips` for long loops, `sharpen` and `overwritten` for values that a loop replaces, `kept_unsigned` and `kept_signed` for storing a number in few bits without losing anything, and `smallest` for exact ranges. See the [range checks](tests/smart.js) and [native storage tests](tests/storage-native.js).

## Lists

A list grows and shrinks, so its length can depend on the input. The compiler follows it, also through loops:

<!-- accepted -->
```raptor
def total(n: int) -> int:
    list xs: int[100] = []
    var i = 0
    while i < n and len(xs) < 100:
        append(xs, i)
        i = i + 1
    var sum = 0
    while len(xs) > 0:
        let v = pop(xs)
        sum = sum + v
    return sum
```

`int[100]` is the most elements it can hold. `append(xs, v)` checks for room first and computes `v` after that. Without it, the compiler counts the appends, and gives a list that grows in a `while` loop room for 1,024. Without the second test in the first loop, this program is refused:

<!-- refused -->
```raptor
def fill(n: int) -> int:
    list xs: int[100] = []
    var i = 0
    while i < n:
        append(xs, i)
        i = i + 1
    return len(xs)
```

```text
CapacityError at line 5 — The list may be full. Check its length first, or give it more room, such as list xs: int[1000] = []. This happens when n >= 101, for example in fill(101).
```

`pop` can also hand its error over, with `?` or `match`:

<!-- accepted -->
```raptor
def last_two(n: int) -> Result[int]:
    list xs = []
    if n > 0:
        append(xs, n)
    if n > 3:
        append(xs, 5)
    let b = pop(xs)?
    match pop(xs):
        ok(a):
            return a + b
        err(EmptyError):
            return b
```

## Deep recursion

A call inside an expression needs memory until it returns. Many languages give that a small fixed stack, and a deep recursion ends the program. In a native Raptor program, such a function gets a stack of up to a quarter of the free memory. The interpreter keeps up to a million open calls. Beyond that, both stop with `HostLimitError`, as for a number that is too large for the memory.

## How it is decided

Ranges, requirements and tests settle most operations. For the rest, the question is turned into one that the halting machine already answers. The compiler rewrites the function so that

- it **returns** where the original would go wrong, and
- it **runs forever** where the original would return.

The new function halts exactly when the original goes wrong. So "never halts" means safe, "always halts" means never safe, and "depends" comes with the inputs on each side.

For one operation there are two such rewrites. One returns when that operation is bad. The other returns when the operation is reached and is fine. If the first can halt and the second never does, the divisor IS ZERO whenever a run gets there.

This accepts more than a check of ranges does:

<!-- accepted -->
```raptor
def odd(n: int) -> int:
    var x: int = 2 * n + 1
    var i: int = 0
    while i < 9:
        x = x + 2
        i = i + 1
    return 100 / x
```

Here `x` can be any size and either sign, and it is never zero because it stays odd.

A function that calls itself is handled by induction. This one is unsafe for every `n` from 4 up, because each larger call reaches 4 on its way down. The machine finds that, and refuses it:

<!-- refused -->
```raptor
def ladder(n: int) -> int:
    if n <= 0:
        return 1
    return ladder(n - 1) + 10 / (n - 4)
```

With `require n <= 3`, which is what it suggests, it compiles:

<!-- accepted -->
```raptor
def ladder(n: int) -> int:
    require n <= 3
    if n <= 0:
        return 1
    return ladder(n - 1) + 10 / (n - 4)
```

The example of each proved region is also run. If a proof and a run ever disagreed, the machine would stop with an error instead of answering.

## Can we always tell?

[Faults.lean](proof/Faults.lean) proves both sides for a small core language with integers, loops and tests. In its names, a program that divides by zero "fails":

| Theorem | It says |
|---|---|
| `fails_is_halts` | A program divides by zero exactly when the rewritten program halts. |
| `divisor_correct` | If every changing variable has a range, a program can compute which of the three answers is true: is not zero, is zero, or may be zero. |
| `faults_exact` | It can also compute exactly the inputs that divide by zero. |
| `index_fails` | An index is the same question, asked with two comparisons. |
| `need_fails` | So is taking from an empty list or adding to a full one, asked with one comparison. |
| `store_fails` | Storing in a range goes wrong above it, below it, and nowhere else. |
| `errors_are_halts` | A program with ranges overflows, underflows or divides by zero exactly when the rewritten program halts. |
| `errors_exact` | If every changing variable has a range, a program can compute exactly the inputs that do. |
| `fault_limit` | For all programs, no program can tell whether one divides by zero. |
| `fault_limit_inputs` | It cannot even tell "for every input" from "for no input". |
| `never_fails` | If each body only makes calls that are covered, nothing goes wrong at any depth. |
| `sure_fails` | The induction rule for functions that call themselves. |

So some safe programs will always be refused. That number can only become smaller. The proofs are about the core language and these rules. The compiler itself is tested, not proved.

## Limits

- **Memory can still run out.** Large numbers, input buffers and deep recursion can exceed the host’s resources. Some paths report `HostLimitError`. The operating system can also terminate a process.
- The world outside can fail, such as a closed output. Reading and writing have errors of their own, which the program has to handle too.
- `raptor safe` answers for `text` and arrays by their length. It has no conditions about the elements, such as "some element is 0", and says UNKNOWN for that part.
