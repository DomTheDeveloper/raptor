# What Raptor can do before the program starts

Run these commands from the repository root on Linux x86-64. The default build makes the optimization choice. The examples use ordinary functions, loops and recursion.

## Precompute the fixed part of a sensor correction

```sh
./raptor build examples/automatic/calibrate.rap -o /tmp/calibrate
./raptor verify /tmp/calibrate
/tmp/calibrate 2048
/tmp/calibrate 2049
```

The loop in [calibrate.rap](calibrate.rap) adds 32 products. The bias in every product is fixed at 2. Raptor evaluates `reference(2)` once, at compile time. The remaining expression is `5 * sample + 11968`. The two calls print **22208** and **22213**.

Inspect the compiler receipt with `python3 -m json.tool /tmp/calibrate.cert.json`. The field `ir.detail.precomputed.calls` records the helper, arguments and result. On x86-64, one `lea` can implement the remaining arithmetic. Input checks, decimal conversion and output still run.

## Try different inputs

The last function is the entry point. Substitute a filename in the same build command.

| Program | Arguments | Result | Work done ahead of time |
|---|---|---|---|
| [invoice.rap](invoice.rap) | `23 1 2` | Total in cents, then 1375 | Evaluate three pricing tiers for all 256 quantity, rush and zone combinations. |
| [shipment.rap](shipment.rap) | `25` | 710 | Fold 48 + 36 into 84 units, then 7 cartons and a base charge of 660. Keep twice the live extra charge. |
| [savings.rap](savings.rap) | `120` | 1001245 | Calculate 121 possible balances, including month zero, with monthly rounding to cents. |
| [seating.rap](seating.rap) | `10 1` | 140 | Run both seating loops for all 52 combinations of rows and aisle widths. |
| [labels.rap](labels.rap) | `120` or `1024` | 480 or 4869 bytes | Share a prefix for requests up to 128 labels. Larger jobs run the original loop. |
| [byte-count.rap](byte-count.rap) | `65536` | 3 | Replace repeated division by 256 with a bit-width calculation. Zero uses zero payload bytes. |
| [partial.rap](partial.rap) | `7` | 102850 | Evaluate the recursive count at 100 and add three times the input. |
| [branching.rap](branching.rap) | `200` | 3694786 | Reuse repeated recursive calls and store the results for inputs 0 through 200. |
| [step-table.rap](step-table.rap) | `127` | 24258 | Evaluate the recurrence with its changing step size. |
| [bins.rap](bins.rap) | `23` | 21824 | Fill and sum a 32-element local array for each admitted input. |
| [products.rap](products.rap) | `13 7` | 91 | Pack all 16 × 16 multiplication results, sharing byte slices. |
| [fizz-range.rap](fizz-range.rap) | `100` | 413 bytes | Use one 545-byte payload and a length table for all 129 admitted limits. |
| [../Fizz.rap](../Fizz.rap) | `1024` | 4801 bytes | Keep the general program for limits outside the precomputed range. |

A fixed result, a finite table and an expression with live inputs are different optimizations. The compiler checks the input contract before using a table. An out-of-range request for `fizz-range.rap` fails its declared contract. The original `Fizz.rap` accepts larger limits and runs the loop on a miss.
