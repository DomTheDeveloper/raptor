# Skipping repeated work

Compile the [branching example](rotor.rap) from the repository root. The step count and seed stay unknown until launch.

```sh
./raptor build examples/cycles/rotor.rap -o /tmp/rotor
./raptor verify /tmp/rotor
/tmp/rotor 3 42
/tmp/rotor 1000000000000 42
```

The first invocation adds the first three updated values. Starting at 42, the state changes to 766, then 880, then 441, for a total of 2,087. The second invocation prints `560384615385551`.

```python
def rotor(n: int[0..1000000000000], seed: int[0..1008]):
    x = seed
    total = 0
    for i in range(n):
        if x < 512:
            x = (x*x + 11) % 1009
        else:
            x = (5*x + 77) % 1009
        total += x
    return total
```

For this program Raptor can inspect all 1,009 seeds during compilation. It groups states with the same future contributions into 746 classes. For seed 42 the graph has eight initial transitions followed by a 13-step cycle. Each full turn adds 7,285. The generated code uses the cycle length and prefix sums to skip repeated work.

Run `./raptor plan examples/cycles/rotor.rap` and look for `orbit-fold`. The [custom instruction guide](../../certified/ISA.md) explains the tables. A different strategy, `cycle-jump`, detects repeated states at runtime. Try `./raptor plan examples/cycles/double.rap` to see it. When the compiler cannot justify a shortcut it retains the ordinary computation.

| Program | What to try |
|---|---|
| [chain](chain.rap) | A recursive nonlinear update with an input seed |
| [double](double.rap) | A recursive call that updates two arguments simultaneously |
| [meter](meter.rap) | A helper with an input parameter and a signed sum |
| [rabbits](rabbits.rap) | Two recursive calls reduced to a pair of previous values |
| [rotor](rotor.rap) | Branching arithmetic with an accumulated result |
| [rota](rota.rap) | Weekend duty shared by eleven teams |
| [signal](signal.rap) | A traffic light with a variable green interval |
| [bounce](bounce.rap) | A point reflecting around a 64-pixel ring |

[Cycle proof](../../proofs/structure/CycleJump.lean) · [Custom instructions](../../certified/ISA.md)
