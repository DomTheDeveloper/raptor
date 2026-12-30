# What Raptor accepts

A plain `def` requires a termination proof, just like `halt def`. Use `mayhalt def` when the checker cannot establish termination and you want to allow a potentially unbounded run. [Termination](HALTING.md) explains all five modes. The compiler also checks [operations such as division and indexing](SAFETY.md#how-it-is-decided). It can reject safe code if it cannot establish the necessary conditions.

Run `node certified/tests/accepts.js` to check the programs on this page.

## `and`, `or`, `not`

`not` binds tighter than `and`, which binds tighter than `or`. The right side runs only if the left side has not settled the answer, so a test can guard the one after it.

```raptor
halt def main(a: int[100], x: int) -> int:
    var i: int = 0
    while i < len(a) and a[i] != x:
        i += 1
    return i
```

They join comparisons and [bools](#everyday-forms).

## Everyday forms

These forms are rewritten into the ones above before anything is checked, so the checker trusts nothing new.

```raptor
const SIZE = 4

def is_small(n: int) -> bool:
    return 0 <= n < 10

def squares(n: int) -> int[=SIZE]:
    var out: int[=SIZE] = 0
    for i in range(SIZE):
        out[i] = (n + i) ** 2
    return out

halt def main(n: int, stop: int) -> int:
    var total = 0
    let row = squares(n)
    for i, x in enumerate(row):
        if x == stop:
            break
        elif not is_small(x):
            continue
        total += x if i > 0 else 100
    for k in range(n, 0, -2):
        total += k
    assert total * total >= 0
    return total
```

| Form | Notes |
|---|---|
| `break`, `continue`, `pass`, `elif`, `while true` | |
| `for i in range(a, b, step)` | The ends can be computed. The step is a number. The ends are fixed when the loop starts. |
| `for i, x in enumerate(a)` | |
| `xs[1:4]`, `xs[:-1]`, `xs[-1]` | Parts of an array, and places counted from the end |
| `[x * x for x in xs if x > 0]` | A list from a loop |
| `v in xs`, `v not in xs`, `v in range(a, b)` | |
| `max(xs)`, `min(xs)` | It has to be proved that `xs` has an element. |
| `sum(x * x for x in xs if x > 0)`, `any(...)`, `all(...)`, `max(...)`, `min(...)` | A loop inside an expression, without a list |
| `[1, -1, 0, 0][d]` | One element of an array that is written out |
| `var a: int[=10] = [i for i in range(10)]` | It has to be proved that the loop gives exactly ten elements. |
| `bool`, `true`, `false` | For variables, parameters and results. A bool is not a number. |
| `x if test else y`, `0 <= n < 10` | |
| `case 0 \| 1:`, `case _:` | `match` on a number |
| `let a = [1, 2, 3]`, `var x = n + 1` | The type is found from the value. |
| `-> int[=3]`, `-> int[100]` | A function can return an array of a fixed size, or of any size up to a limit. |
| `var g: int[=3][=4] = 0`, `g[i][j]` | Rows and columns. Each index is checked by itself. |
| `a, b = b, a` | Also for elements and fields |
| `abs`, `sum`, `max(a, b, c)`, `**`, `<<`, `>>`, `&` | The power, the shift and the mask are numbers. `&` takes a mask of low bits, such as 7 or 255. |
| `0xff`, `0b101`, `1_000_000`, `const N = 4` | |
| `assert test` | It must be proved. It never fails while running. |
| Functions in any order, and functions that call each other | A call to the partner must be a `return` of its own. |

## Records

A record groups fields under one name. The keyword `object` also declares a record. Local objects can hold literal `text` fields. Declare it above the first function, with one field per line. A field is an `int`, a range, a `nonzero int` or a record declared earlier.

```raptor
record Point:
    x: int
    y: int

record Box:
    low: Point
    high: Point

halt def cover(b: Box, p: Point) -> Box:
    require b.low.x <= b.high.x and b.low.y <= b.high.y
    ensure result.low.x <= result.high.x and result.low.y <= result.high.y
    let low = Point(min(b.low.x, p.x), min(b.low.y, p.y))
    let high = Point(x=max(b.high.x, p.x), y=max(b.high.y, p.y))
    return Box(low, high)

halt def main(points: Point[100]) -> int:
    if len(points) == 0:
        return 0
    var b: Box = Box(points[0], points[0])
    for p in points:
        b = cover(b, p)
    return (b.high.x - b.low.x) * (b.high.y - b.low.y)
```

- **Values are copied.** After `var q: Point = p`, changing `q.x` leaves `p` alone. `p = Point(p.y, p.x)` reads both old fields before it writes either one.
- **Records work as** `let` and `var` variables, arguments, results of helper functions and array elements (`var a: Point[=9] = Point(0, 0)`). `==` and `!=` compare every field.
- **`require` and `ensure`** can name fields. A caller may rely on what a helper ensures.
- **Storage.** The compiler can keep individual fields in scalar variables. Eligible copied locals share [Perceus storage](PERCEUS.md) until a write needs a separate buffer.
- **From outside,** pass one number per field in order. An array of records is one list per field: `[[1,5,3],[2,9,-1]]` holds the points (1, 2), (5, 9) and (3, -1). Lists of different lengths are refused.

Limits: the last function must return an integer. Array elements must be plain `int` fields, without ranges. A record holds at most 32 integers. A record cannot contain an array or itself. A helper that returns a record cannot be called in a `while` condition or to the right of `and` or `or`; store its result with `let` first.

## Loops over several variables

The checker looks for relations between variables that hold on every trip, such as `0 <= lo` and `hi <= len(a)`. It also looks for a quantity that must run out.

```raptor
halt def main(a: int[1000], x: int) -> int:
    var lo: int = 0
    var hi: int = len(a)
    while lo < hi:
        let mid: int = (lo + hi) / 2
        if a[mid] < x:
            lo = mid + 1
        else:
            hi = mid
    return lo
```

Replace `lo = mid + 1` with `lo = mid` and it is refused, because the loop can then run forever. A plain `def` would accept it.

## Local arrays

Start with `var xs = []` or a literal like `var xs = [1, 2]`. Raptor infers the element type and space needed for supported growth. Use `xs.append(3)`, `xs.pop()`, `xs.clear()` and `xs.replace(0, 4)` for updates. Reads and writes still require a valid index. A local copy has independent value semantics. See [inference and ownership](PERCEUS.md) for the supported cases.

Use `xs: int[]` when the input can have any supported length. An explicit bound can narrow the input contract. The following example needs a specific initial length.

`var name: int[=N] = value` makes an array of exactly `N` integers. This one counts the ways to climb `n` stairs in steps of one or five. Every position read or written must be shown to be in bounds. A function can change the arrays that it is given.

```raptor
halt def main(n: int) -> int:
    require n >= 0 and n <= 100
    var ways: int[=101] = 0
    ways[0] = 1
    var i: int = 1
    while i <= n:
        ways[i] = ways[i - 1]
        if i >= 5:
            ways[i] += ways[i - 5]
        i += 1
    return ways[n]
```

The compiler also knows how many elements pass a test, and what all of them add up to. That is how it sees that a queue in a search never gets a second copy of a place, and that a counting sort has room for each element:

```raptor
halt def main(xs: int[0..9][500]) -> int:
    var count: int[=10] = 0
    for x in xs:
        count[x] += 1
    list out: int[0..9][500] = []
    for v in range(10):
        for i in range(count[v]):
            append(out, v)
    return len(out)
```

A function that calls itself can do the same with a list of its caller. Nobody has to write down how much room it needs. The compiler finds that `visit` needs a free place for each element that is not marked yet, and checks that every call has it:

```raptor
halt def visit(next: int[0..4][=5], seen: bool[=5], order: int[5], here: int[0..4]):
    if seen[here]:
        return
    seen[here] = true
    visit(next, seen, order, next[here])
    append(order, here)

halt def main(next: int[0..4][=5]) -> int:
    var seen: bool[=5] = false
    list order: int[5] = []
    for here in range(5):
        visit(next, seen, order, here)
    return len(order)
```

It may call itself more than once, and then the room grows with a power. Here 1,023 places are proved to be enough for 10 discs:

```raptor
halt def move(n: int[0..10], a: int, b: int, c: int, out: int[1023]):
    if n > 0:
        move(n - 1, a, c, b, out)
        append(out, a * 3 + b)
        move(n - 1, c, b, a, out)

halt def main() -> int:
    list out: int[1023] = []
    move(10, 0, 2, 1, out)
    return len(out)
```

A search that goes round a hash table ends, because there are fewer keys than places:

```raptor
halt def main(xs: int[0..999][=20]) -> int:
    var keys: int[=64] = -1
    var n = 0
    for x in xs:
        var i = x % 64
        while keys[i] != -1 and keys[i] != x:
            i = (i + 1) % 64
        if keys[i] == -1:
            keys[i] = x
            n += 1
    return n
```

A search with a stack of its own ends as well, and the stack never gets too long:

```raptor
halt def main(road: int[0..1][=36], start: int[0..5]) -> int:
    var seen: bool[=6] = false
    list stack: int[0..5][6] = [start]
    seen[start] = true
    var n = 0
    while len(stack) > 0:
        let u = pop(stack)
        n += 1
        for v in range(6):
            if road[u * 6 + v] == 1 and not seen[v]:
                seen[v] = true
                append(stack, v)
    return n
```

A counting sort may also turn its counts into places. The compiler proves that each place is inside the array:

```raptor
halt def main(xs: int[0..9][=20]) -> int:
    var count: int[=10] = 0
    for x in xs:
        count[x] += 1
    for v in range(1, 10):
        count[v] += count[v - 1]
    var out: int[=20] = 0
    for x in xs:
        count[x] -= 1
        out[count[x]] = x
    return out[10]
```

The rules are proved in [Marks.lean](proof/Marks.lean), [Sums.lean](proof/Sums.lean), [Growth.lean](proof/Growth.lean) and [Places.lean](proof/Places.lean).

## Recurrences

A function of one shrinking integer may call itself several times, up to 16 steps back, when its first tests cover every value it can reach. The compiler keeps only the last few answers, so each one is computed once.

```raptor
halt def main(n: int) -> int:
    require n >= 0
    if n <= 1:
        return n
    return main(n - 1) + main(n - 2)
```

Raptor permits recursive calls inside expressions. Recursive evaluation can still reach [host memory limits](SAFETY.md#deep-recursion). With `mayhalt def`, an `ensure` clause describes the result **if** the call returns.

## Requirements between inputs

`require` can compare parameters and lengths using `+`, `-` and `*`. It is checked when the program starts and must be proved at every call.

```raptor
halt def pick(a: int[50], i: int) -> int:
    require i >= 0 and i < len(a)
    return a[i]

halt def main(a: int[50]) -> int:
    if len(a) == 0:
        return 0
    return pick(a, len(a) - 1)
```

## Larger inputs

An input array can declare up to 1,000,000 elements.

## Still refused

- Floating point, hash maps, text fields in records and function values. The language does not have them.
- Giving one array twice to a function that changes it.
- `halt def` on a loop whose end depends on an open question, such as Collatz, or on deeper arithmetic, such as repeated digit sums or how sorted an array is. A plain `def` accepts all of these, and `somehalt def ... when` can promise the inputs that are known to halt.
- A record that contains itself, such as a tree.
- The certified assembly and allocation-free C targets refuse helper functions, local arrays, inputs longer than 1,024 elements and requirements between inputs. The assembly target also takes at most eight integers, counting each record field. Use the general build.

The everyday forms are in [sugar.js](src/sugar.js) and records in [records.js](src/records.js). The other rules are in [relations.js](src/relations.js) and [termination.js](src/termination.js). The mathematics behind them is checked in [Relations.lean](proof/Relations.lean). To learn whether and when a program halts, use [the halting machine](HALTING.md).
