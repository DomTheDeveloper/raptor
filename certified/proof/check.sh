#!/usr/bin/env bash
# Check every Lean proof here.   check.sh [MATHLIB]
# LEAN can name the lean binary (4.33.1 was used). Turing.lean needs a built copy of
# Mathlib v4.33.1, given as MATHLIB. Without it, that one file is skipped.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); lean=${LEAN:-lean}; mathlib=${1:-}
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; cp "$here"/*.lean "$w"; cd "$w"
check(){ # A proof with a hole, a warning or an axiom of its own fails.
  "$lean" --trust=0 -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" || { cat "$1.log"; return 1; }
  local more; more=$(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$1.log" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
  [[ -z $more ]] || { echo "$1 uses the axiom $more"; return 1; }
  echo "$1: $(grep -c '^#print axioms' "$1.lean") theorems listed, standard axioms only"
}
export LEAN_PATH=$w
jobs=(); for f in Calls Cost Fast Growth Halting Kernel Least Marks Numbers Places Relations Rounding Shrink Slots Smart Sums; do check $f & jobs+=($!); done
{ check Theory && check Primes && check Decided; } & jobs+=($!)
check Decide; check Limits & limits=$!; check Predict & predict=$!; wait $limits; wait $predict; check Pairs; check Endless; check Faults
if [[ $mathlib ]]; then
  LEAN_PATH=$w:$mathlib/.lake/build/lib/lean
  for p in "$mathlib"/.lake/packages/*; do LEAN_PATH+=:$p/.lake/build/lib/lean; done
  check Turing
else echo 'Turing: skipped, it needs Mathlib'; fi
for j in "${jobs[@]}"; do wait "$j"; done
echo PASS
