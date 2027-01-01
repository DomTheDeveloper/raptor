#!/bin/bash
set -euo pipefail
bash test.sh
python3 steps.py | tee results/steps.txt
python3 validation.py | tee results/validation.txt
python3 membercheck.py | tee results/membercheck.txt
python3 cross.py | tee results/cross.txt
bash sanity.sh | tee results/sanitizers.txt
echo PASS
