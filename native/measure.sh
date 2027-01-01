set -euo pipefail
python3 build.py >results/build.txt 2>&1
raptor/raptorc programs/members.rap --pipeline bin/members-native
python3 race.py
python3 batch.py
echo FINISHED
