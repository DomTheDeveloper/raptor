#!/usr/bin/env bash
# Check compiler-generated certificates and selected standalone models.
# The separate certified/proof/check.sh suite uses a different Lean version.
set -euo pipefail

lean=${RAPTOR_LEAN:-${LEAN:-lean}}
if ! command -v "$lean" >/dev/null; then
    echo 'Install Lean 4.19.0 or set RAPTOR_LEAN to its executable.' >&2
    exit 1
fi
case $lean in
    */*) lean="$(cd "$(dirname "$lean")" && pwd)/$(basename "$lean")" ;;
esac
export RAPTOR_LEAN="$lean" LEAN="$lean"
cd "$(dirname "$0")/.."
version=$("$lean" --version)
if [[ $version != *'version 4.19.0,'* ]]; then
    echo "These certificate tests target Lean 4.19.0. Found $version" >&2
fi

node certified/tests/soundness.js --lean
node certified/tests/compare.js --lean
node tests/growth.js --lean

for model in core/bytes/ByteSum.lean proofs/*.lean proofs/cache/*.lean \
             proofs/foundation/*.lean proofs/functional/*.lean \
             proofs/perceus/*.lean plugins/inverse/proofs/Inverse.lean; do
    echo "Checking $model"
    "$lean" --trust=0 -DwarningAsError=true "$model"
done
echo 'PASS compiler certificates and selected Lean models'
