# Plain functions and checked errors

Write the calculation once. Put a restriction on the inputs only when every caller is supposed to satisfy it. If the condition is part of normal use, give it a named outcome that callers can handle.

## When zero is outside the contract

```raptor
def divide(a, b):
    require b != 0
    return a / b
```

An internal call must establish that its divisor is nonzero. A zero supplied by an external caller fails input validation with `InvalidError`. The requirement does not supply a default answer. If you remove the requirement without handling zero, the checked compiler refuses the division and identifies the source line.

### Choose how much to spell out

You can add annotations independently. These two versions have the same contract as the short example above. Use either one in its place.

**Mixed**

```raptor
def divide(a, b: nonzero int):
    return a / b
```

**Fully annotated**

```raptor
halt def divide(a: int, b: nonzero int) -> int:
    return a / b
```

Plain `def` already requires termination. A first assignment such as `s = x + y` can also be written `var s = x + y` or `var s: int = x + y` for an integer local. You can put bounds in a type or in a requirement. Dropping both removes the restriction on what callers can pass. A type that adds a restriction changes the contract.

## When zero is a possible input

```raptor
def divide(a, b):
    if b == 0:
        return error(DivideByZero)
    return a / b

def ratio_or(a, b, fallback):
    match divide(a, b):
        ok(value):
            return value
        err(DivideByZero):
            return fallback
```

The first function can return either a quotient or a named error. The second makes the recovery decision. Passing `12, 3, 9` returns `4`. Passing `12, 0, 9` returns `9`. The fallback is a caller choice and can be zero, nonzero or a computed value.

A direct `return error(...)` in a function with an inferred scalar result opts it into checked errors. Use a known name such as `Invalid`, `OutOfBounds` or `DivideByZero`. A typo in the name is a compile error. Ignoring a fallible call, assigning its result directly to a number, or leaving a possible outcome out of a match fails checking. An explicit error exit does not excuse an unchecked operation elsewhere in the function. An explicit `?` passes a failure to a fallible caller. A direct tail call back to the same function continues that function.

The longer syntax remains available, including for functions that only pass errors through.

```raptor
def forward(a, b) -> Result[int]:
    return divide(a, b)?
```

## Try it

Run from the repository root with Python 3.11+, Node.js and a C++17 compiler with GMP.

```sh
./raptor check examples/safety/divide.rap
./raptor run examples/safety/divide.rap --args '[12,3]'
./raptor run examples/safety/divide.rap --args '[12,0]'
./raptor run examples/safety/recover.rap --args '[12,0,9]'
./raptor certify examples/safety/guarded.rap
```

The third command deliberately exits with status 1, writes `DivideByZeroError` to standard error and leaves standard output empty. The fourth command handles that same case and exits successfully. For the general language, `check` reports termination, fallibility and error names for the entry point as written, before optimization.

## What strict certification checks

Use `certify` on the computation behind the input boundary. It checks **every function**, including unused helpers. An error-returning helper is disallowed here even if its caller handles every error. A local match on a risky expression is allowed when it handles all outcomes by name. The strict path rejects wildcard error handlers, I/O, unproved termination and remaining wrapping or clamping operations. It supports ordinary scalar integer interfaces and a restricted set of input contracts.

For each function the report gives an input accepted by the VM's contract checks. The witness search substitutes an inert body. A witness establishes that the contract admits at least one input. The compiler checks the body separately for the admitted domain. Reports include a SHA-256 digest of the source bytes.

| Refusal | Meaning |
|---|---|
| `EmptyDomainError` | The search exhausted the supported finite possibilities without finding an admitted input. |
| `WitnessUnknownError` | The search could not establish a witness within its limits. A valid input may exist. |
| `WitnessUnsupportedError` | A parameter, result or requirement is outside the supported fragment. |
| `EffectsError` | The strict core requires pure functions with a termination proof and plain results. |
| `WildcardError` | Name each handled error. |
| `ArithmeticPolicyError` | Use exact arithmetic or prove the value fits. |

The search tries at most 4,096 candidate tuples per function and reduces its budget for larger expressions. It handles single-variable bounds and comparisons of integer expressions using addition, subtraction and multiplication. For instance, `x*x == 1369` has solutions at ±37, yet the current unbounded search can return unknown. Every refusal exits with a nonzero status.

These checks rely on the Raptor checker, VM and compiler. They do not establish correctness of the generated machine code for every program, freedom from host resource exhaustion, or the validity of pointers from foreign code. The [native column interface](COLUMNS.md#find-the-bad-row) describes the C caller's responsibilities. A claim of greater safety than SPARK would require comparable proof obligations, independent validation and evidence across those boundaries.

## Check the implementation

The [coordinate example](../examples/columns/coordinate.rap) uses plain `def`, first assignment and two `require` lines. For eligible integer kernels the compiler uses those literal bounds in the same native path as an annotated interval. The source checker still decides which inputs are legal. Internal estimates of intermediate values cannot change that contract.

```sh
node certified/tests/explicit-errors.js
node certified/tests/optional-syntax.js
node certified/tests/witness.js
node certified/tests/smart-assignment.js
python3 -B certified/tests/safety-cli.py
python3 -B certified/tests/column-diagnostics.py

```
