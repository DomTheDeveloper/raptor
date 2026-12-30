# Builds, receipts and caches

Run these examples from the [repository root](../README.md). Choose a fresh output directory for each experiment.

## Inspect a rewrite

```sh
./raptor rewrite tests/exact.rap
./raptor lint tests/exact.rap
./raptor plan tests/exact.rap
./raptor emit tests/exact.rap -o build/generated
```

The [example](../tests/exact.rap) computes `(x * d) / d`. Its parameter `d: nonzero int` lets the compiler reduce the expression to `x`. The input check survives the rewrite. Look in `build/generated/ir.json` for the obligations and inspect the generated files next to it.

Both `rewrite` and `lint` leave the file alone. Use `lint --check` for a nonzero exit status when a simplification is available. The explicit `lint --fix` option saves a backup before applying a supported edit.

## Replay a local build

```sh
./raptor build tests/exact.rap -o build/exact
./build/exact 42 -7
./raptor verify build/exact --source tests/exact.rap
./raptor exec build/exact --args '[42,-7]'
```

Both executions print `42`. Passing zero for the divisor fails. The executable and its adjacent `build/exact.cert.json` receipt belong together.

| Command | What it checks |
| --- | --- |
| `check` | Source admission, selected profile and obligations. |
| `plan` | The selected representation, transformations and generated file digests. |
| `cost` | Time and storage estimates for the source model. These are independent of measured native performance. |
| `verify --quick` | Local artifact, receipt, request and environment consistency. Skips compilation. |
| `verify` | Repeats the build without relying on saved objects. With `--source`, also compares the supplied source bytes. |
| `exec` | Performs full verification and then runs the artifact with the supplied arguments. |

The receipt includes the source, compiler fingerprint, checkout path, CPU features, tool versions and selected environment fingerprints. Rebuild from source after moving the checkout or changing toolchains. Repeat the original `--plugin` flags in the same order. A receipt is a reproducibility record. Only run artifacts and plugins you trust.

## Give the optimizer more time

```sh
mkdir -p build
cat > build/scale.rap <<'RAP'
def scale(a: int, b: int, c: int, d: int, e: int) -> int:
    return a*e+b*e+c*e+d*e
RAP
./raptor build build/scale.rap -o build/scale --optimize-budget 2s \
    --progress --releases build/versions
./build/scale 1 2 3 4 5
./raptor verify build/scale --source build/scale.rap
```

The executable prints `50`. A `ready` event on standard error announces the initial build. Optional polynomial search can then replace it with a replayed improvement. The search budget excludes mandatory compilation and verification. A run may finish without an upgrade. Repeating the command can resume a saved search.

By default, Raptor stores local data under `$XDG_CACHE_HOME/raptor` or `~/.cache/raptor`. Set `RAPTOR_CACHE` to choose a private directory. Use `./raptor cache stats` to inspect the eight compilation stages and `./raptor cache verify` to check entries. The `clean` action removes entries for those stages. Precompiled headers and analysis reports have separate storage. Use `build --no-cache` for an isolated compilation.

## Measure the arithmetic on your machine

```sh
mkdir -p build
./raptor bench --out build/timings.csv
```

The [benchmark](../bench/run.py) compares the original and rewritten forms of [exact](../tests/exact.rap) and [cancel](../tests/cancel.rap). It alternates execution order, checks the answers, and saves 25 paired trials for each operand size. The samples measure calls to the generated functions. Compiler startup and process launch are outside the timer. Use a fresh CSV path each time.
