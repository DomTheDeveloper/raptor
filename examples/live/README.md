# Raptor with inputs supplied at run time

Compile [pair-distance.rap](pair-distance.rap) once. Choose the input after the build. From the repository root, run

```sh
./raptor build examples/live/pair-distance.rap -o /tmp/pairs
./raptor verify /tmp/pairs
/tmp/pairs 4
/tmp/pairs 100000
```

The two runs print `20` and `8333333332500000000`. An argument of `100001` still fails the declared range check.

## Where did the loops go?

```python
def pair_distance(n: int[0..100000]):
    total = 0
    for i in range(n):
        for j in range(i):
            total += (i-j)*(i-j)
    return total
```

For four points, the successive rows contribute 0, 1, 5 and 14. Each row adds the squares of the distances to the earlier points. At 100,000 points, the inner statement would run 4,999,950,000 times.

Raptor works out how the sum changes when one row is added. It repeats this operation symbolically until the change is identically zero. For this program the fifth difference is zero, so a degree-four polynomial gives the exact answer for any permitted input.

$$
\sum_{i=0}^{n-1}\sum_{j=0}^{i-1}(i-j)^2 = \frac{n^2(n^2-1)}{12}.
$$

The numerator at 100,000 is too wide for a 64-bit integer. The compiler finds two products of consecutive integers and halves each one first. That leaves the equivalent expression

$$
\frac{1}{3}\left(\frac{n(n-1)}{2}\right)\left(\frac{n(n+1)}{2}\right).
$$

The product of the halves can still exceed one word. Raptor knows it is three times the answer and that the answer fits. It uses unsigned multiplication by the inverse of three modulo $2^{64}$ to recover the exact quotient. [Lean checks the identity and bounds](../../proofs/structure/LivePairs.lean). The generated arithmetic has no input-dependent loop and requires no table of answers.

Inspect the compiler's decision in the build receipt.

```sh
python3 -c 'import json; print(json.load(open("/tmp/pairs.cert.json"))["ir"]["detail"]["symbolic"])'
```

Look for `degree = 4`, `innerDegree = 3` and `pairedRoots = [-1, 0]`. The two roots identify the starts of the consecutive factor pairs.

## Eight more live programs

| Source | Runtime inputs | Work eliminated |
|---|---|---|
| [panel](panel.rap) | Rows and columns | Rectangular double sum |
| [recursive-power](recursive-power.rap) | Number of terms | Recursive sum of squares |
| [signal-energy](signal-energy.rap) | Length, gain and bias | Loop and calls through two pure helpers |
| [trajectory](trajectory.rap) | Ticks, speed and acceleration | Three coupled updates, including a squared position |
| [sampling](sampling.rap) | Start and stop | Stride-three loop, including empty ranges |
| [shift-pay](shift-pay.rap) | Shift count and two pay rates | Alternating rates with an odd final shift |
| [three-phase](three-phase.rap) | Tick count and three values | Repeated rotation and sum |
| [reversal](reversal.rap) | Count, start and reflection constant | Repeated reflection, determined by parity |

The compiler requires exact symbolic identities, a known change in the loop condition and safe arithmetic. Unsupported programs retain the existing compilation paths.
