# Contributing to Raptor

A small program that demonstrates a problem is the best starting point. Include the command you ran, the expected and observed output, your operating system, and the versions reported by `python3 --version`, `node --version` and `g++ --version`. For native code issues, include `./raptor cpu` if useful. Check all output for private paths and data before sharing. A build receipt contains the complete source.

## Run the checks

Follow the [setup instructions](README.md#run-it). Run commands from the root of a trusted checkout. The standard tests need no network access or package downloads.

| Command | Coverage |
| --- | --- |
| `./raptor test` | Quick-start CLI programs, rejected inputs, native output and replay, collections, arithmetic policies, local services and image generation. |
| `python3 examples/tour/run.py --all` | Runs the [source code tour](examples/tour/README.md) through the public CLI and checks the expected output for each input. |
| `./raptor test --full` | Adds the source code tour, frontend regressions, build cache and optimizer tests, plugin loading, ISA exports and the native integration suite. Allow several minutes. |
| `python3 tests/integration.py` | Builds the supported top-level examples, reuses and replays the outputs, then tests invalid inputs, receipts and artifacts. |
| `python3 scripts/lh-audit.py --all` | Runs the [extended language audit](docs/lh-audit.md), including native arithmetic, byte reductions, solver consistency and standalone regressions. |
| `scripts/check-proofs.sh` | Optional Lean 4.19.0 checks for generated proofs and selected standalone models. |

The graph test checks a clean refusal on CPUs without AVX-512 VBMI, BW and VL. The hardware, WebAssembly and separate prover experiments have additional prerequisites. See [hardware generation](certified/CHIP.md) and [library builds](certified/WORKSPACE.md).

The proof collections use different Lean versions. For the generated certificates, put Lean 4.19.0 on `PATH` or set `RAPTOR_LEAN` to the executable. The [separate proof collection](certified/proof/check.sh) targets Lean 4.33.1. Its `Turing.lean` check needs a matching, prebuilt Mathlib tree. The [loop fusion models](proofs/fusion/) use newer tactics than Lean 4.19.0 provides.

To check the formula and bounds in the README with Lean 4.35.0, run `lean --trust=0 -DwarningAsError=true proofs/structure/LivePairs.lean`.

## Where to change things

- [core/driver.py](core/driver.py) owns CLI arguments. [core/plan.py](core/plan.py) selects a frontend and records the obligations for each build.
- [certified/src](certified/src/) contains the general language parser, checker, interpreter and code generators. Its regression tests live in [certified/tests](certified/tests/).
- [core/build.py](core/build.py) builds and replays artifacts. [tests](tests/) exercises the public interface and the backends.
- [proofs](proofs/) contains mathematical models. [plugins](plugins/README.md) covers opt-in compiler extensions.

## Prepare a change

Add a focused regression test. For an optimization, compare the result against the reference VM on typical inputs, boundary values and invalid inputs. Check that the original input contract still holds. Explain what happens when the optimization does not apply.

Keep generated executables, logs, cache directories and receipts out of the patch. Use `build/` for local output. Run the relevant checks and `git diff --check` before opening a pull request. Describe which commands you ran and any optional checks you skipped.
