#!/bin/sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR"

mkdir -p logs

echo "=== Running verify_all.py ==="
python3 verify_all.py > logs/verify_all.log 2>&1
cat logs/verify_all.log

echo ""
echo "=== Running verify_independent.py ==="
python3 verify_independent.py > logs/verify_independent.log 2>&1
cat logs/verify_independent.log

echo ""
echo "=== ALL VERIFICATION SCRIPTS SUCCEEDED ==="
