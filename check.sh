#!/usr/bin/env bash
# The same offline checks run from the CLI and in CI.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )) || [[ $# == 1 && $1 != --full ]]; then
    echo 'Usage: ./check.sh [--full]' >&2
    exit 2
fi

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export RAPTOR_CACHE="$out/cache" PYTHONDONTWRITEBYTECODE=1
unset RAPTOR_EXPERIMENTAL_FOLDS PYTHONOPTIMIZE

run() {
    printf '\n> %s\n' "$*"
    "$@"
}

run python3 tests/docs.py
run python3 tests/smoke.py
for suite in article catalog foundation functional policies range-sums; do
    run node "certified/tests/$suite.js"
done
run node tests/workspace.js
run node images/emit.js "$out"

if [[ ${1:-} == --full ]]; then
    run python3 examples/tour/run.py --all
    for suite in vectors relations records halting keywords safety everyday recurse sums \
                 growth accepts smart cost; do
        run node --max-old-space-size=640 "certified/tests/$suite.js"
    done
    # Keep the largest analyses in separate, bounded Node processes.
    for part in {0..3}; do
        run node --max-old-space-size=448 certified/tests/least.js "$part/4"
    done
    run node --max-old-space-size=512 certified/tests/tight.js
    run node --max-old-space-size=768 certified/tests/theory.js
    for part in {0..7}; do
        run node --max-old-space-size=640 certified/tests/decided.js "$part/8"
    done
    run node --max-old-space-size=400 certified/tests/marks.js
    run node certified/tests/rooms.js --quick
    run python3 -m unittest discover -s tests -p 'cache_*.py'
    run python3 tests/automatic_cpu.py
    run python3 tests/cold_build.py
    run python3 tests/ledger_evex.py
    run python3 plugins/test_plugins.py
    run python3 certified/tests/safety-cli.py
    run python3 certified/tests/isa.py
    run python3 tests/integration.py
    run python3 scripts/lh-audit.py
fi
echo 'Raptor checks passed.'
