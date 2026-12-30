"""Optional ranking hints from synthetic unsigned kernels, never an identity proof."""

import json
import os
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import tempfile
import time

from . import polynomial, scalar


def _expression(tree, columns):
    # Only canonical integers, array indices and these three tokens reach C.
    if type(tree) is int:
        return f"UINT64_C({tree % (1 << 64)})"
    if type(tree) is str:
        return f"inputs[{columns[tree]}][i]"
    op, a, b = tree
    token = {"+": "+", "-": "-", "*": "*"}[op]
    return f"({_expression(a, columns)} {token} {_expression(b, columns)})"


_ROUNDS = 9
_HARNESS = r"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { rows = 512, repeats = 127 };
static uint64_t inputs[COLUMNS][rows];
static volatile uint64_t checksum;
/* kernels */
static uint64_t (*const kernels[])(void) = { /* table */ };
enum { count = sizeof kernels / sizeof kernels[0] };

static uint64_t ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) exit(1);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

int main(void) {
    uint64_t state = ns();
    for (int round = 0; round <= ROUNDS; ++round) {
        for (int j = 0; j < COLUMNS; ++j)
            for (int i = 0; i < rows; ++i) {
                state = state * UINT64_C(6364136223846793005) + UINT64_C(1);
                inputs[j][i] = state >> 52;
            }
        uint64_t expected = 0, times[count];
        for (int k = 0; k < count; ++k) {
            int id = (round + k) % count;
            uint64_t start = ns(), sum = 0;
            for (int j = 0; j < repeats; ++j) {
                /* Prevent moving the reduction outside the timed loop. */
                __asm__ __volatile__("" ::: "memory");
                sum += kernels[id]();
            }
            times[id] = ns() - start;
            checksum = sum;  /* observable even if all variants share one kernel */
            if (k && sum != expected) return 2;
            expected = sum;
        }
        if (round)  /* discard warm-up */
            for (int k = 0; k < count; ++k) printf("%" PRIu64 "\n", times[k]);
    }
    return 0;
}
"""


def _tree(source):
    parsed = polynomial._read(source)
    if parsed is None:
        raise ValueError("unsupported polynomial")
    return parsed[1]


def _program(source, variants):
    original = _tree(source)
    columns = {name: i for i, name in enumerate(sorted(scalar.degrees(original)))}
    if not columns:
        raise ValueError("no variable inputs")
    functions, slots = {}, {}
    for index in variants:
        proposal = polynomial.explore(source, index)
        if proposal is None:
            raise ValueError("unknown polynomial variant")
        expr = _expression(_tree(proposal[0]), columns)
        slots[str(index)] = functions.setdefault(expr, len(functions))
    # Share a single measurement for orders that produce identical kernels.
    kernels = []
    for expr, slot in functions.items():
        kernels.append(f"""
static __attribute__((noinline)) uint64_t kernel{slot}(void) {{
    uint64_t total = 0;
    for (int i = 0; i < rows; ++i) total += {expr};
    return total;
}}""")
    table = ", ".join(f"kernel{i}" for i in functions.values())
    code = _HARNESS.replace("COLUMNS", str(len(columns))).replace("ROUNDS", str(_ROUNDS))
    return code.replace("/* kernels */", "\n".join(kernels)).replace("/* table */", table), slots


def _worker(directory):
    source, variants = json.load(sys.stdin)
    code, slots = _program(source, variants)
    subprocess.run(["gcc", "-std=c11", "-O3", "-march=native", "-x", "c", "-", "-o", "probe"],
                   cwd=directory, input=code.encode("ascii"), stdout=subprocess.DEVNULL, check=True)
    data = subprocess.check_output(["./probe"], cwd=directory)
    samples = list(map(int, data.split()))
    n = len(set(slots.values()))
    if len(samples) != n * _ROUNDS or min(samples) <= 0:
        raise ValueError("invalid calibration")
    medians = [statistics.median(samples[i::n]) for i in range(n)]
    print(json.dumps({key: medians[i] for key, i in slots.items()}))


def measure(source: str, variants: list[int], remaining_ns: int) -> dict[str, int]:
    """Time 512 × 127 evaluations per batch. Missing data never blocks a build."""
    start = time.monotonic_ns()
    if (type(remaining_ns) is not int or remaining_ns <= 0 or type(source) is not str
            or len(source) > 8192 or not variants or 0 not in variants
            or any(type(i) is not int or i < 0 for i in variants)):
        return {}
    # One deadline covers candidate reconstruction, compilation, and execution.
    # All descendants share a process group and private scratch directory.
    try:
        with tempfile.TemporaryDirectory(prefix="raptor-perf-") as folder:
            request = json.dumps([source, variants]).encode()
            if time.monotonic_ns() - start >= remaining_ns:
                return {}
            with subprocess.Popen(
                [sys.executable, "-BS", "-m", "core.nativeperf", folder],
                cwd=Path(__file__).resolve().parents[1], env=dict(os.environ, TMPDIR=folder),
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                start_new_session=True,
            ) as job:
                try:
                    left = remaining_ns - (time.monotonic_ns() - start)
                    output, _ = job.communicate(request, timeout=max(0, left) / 1e9)
                except BaseException:
                    try:
                        os.killpg(job.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    raise
                if job.returncode:
                    return {}
                result = json.loads(output)
        if time.monotonic_ns() - start < remaining_ns:
            return result
    except (OSError, ValueError, OverflowError, subprocess.SubprocessError):
        pass
    return {}


if __name__ == "__main__":
    _worker(sys.argv[1])
