# Raptor examples

Start with [Raptor by example](tour/README.md). The tour pairs 32 small programs with test inputs you can change. Run commands from the repository root after [setting up the compiler](../README.md#run-it).

```sh
./raptor run examples/tour/basics/scoreboard.rap --args '[5,14,7]'
python3 examples/tour/run.py --all
```

The first command scores five free throws, fourteen two-pointers and seven three-pointers for a total of **54**. The second checks the entire tour.

## Choose a topic

| Topic | Start here |
| --- | --- |
| Conditions, recursion and named errors | [Basics](tour/README.md#basics) |
| Folds, streaks and rolling windows | [Collections](tour/README.md#collections) |
| Color, interpolation and image filters | [Pixels](tour/README.md#pixels) |
| Tables, repeated states and loop elimination | [Compiler shortcuts](tour/README.md#compiler-shortcuts) |
| Arithmetic on bounded integers | [Five policies](policies.rap) and the [policy guide](../certified/POLICIES.md) |
| Function composition and closures | [Functional pipeline](functional.rap) and the [walkthrough](../docs/guide.md#pass-live-data-to-a-function) |
| Compile-time evaluation | [Constant calculations](automatic/README.md) |
| Rewriting programs with live inputs | [Pair distances and other examples](live/README.md) |
| Skipping repeated states | [Cycle detection](cycles/README.md) |
| Hardware generation | [Chip examples](chip/) and the [hardware guide](../certified/CHIP.md) |

Some files outside the tour illustrate rejected or nonterminating programs. For example, `./raptor check examples/deadlock.rap` should fail. The tour contains only terminating examples with expected outputs.
