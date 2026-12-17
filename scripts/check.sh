#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.37.0,'
lake build
lake env python3 scripts/audit.py
python3 -B -E scripts/finite.py | diff -u verification/checks.txt -
echo "Finite replay matched."
