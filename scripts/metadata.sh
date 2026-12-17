#!/bin/bash
# Pass a clean checkout of PalomarSubmission with its Python requirements.
set -eu
cd "$(dirname "$0")/.."
pin=371b10270cd842146ac1d535cfa756092da526ff
test "$(git -C "$1" rev-parse HEAD)" = "$pin"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$1" python3 - "$pin" <<'PY'
import sys, yaml, json
from pathlib import Path
from scripts.submission_contract import load_formalization_metadata
path = Path("formalization.yaml")
load_formalization_metadata(path)
from scripts.source_requirements import inspect_lean_sources
report, errors = inspect_lean_sources(Path.cwd())
if errors: raise SystemExit(str(errors))
print(report)
meta = yaml.safe_load(path.read_text())
config = json.loads(Path("comparator.json").read_text())
workflow = Path(".github/workflows/palomar-preflight.yml").read_text()
if [s["lean"] for s in meta["alignment"]["statements"]] != config["theorem_names"]:
    raise SystemExit("Alignment mismatch")
if workflow.count(sys.argv[1]) != 2:
    raise SystemExit("Workflow pin mismatch")
print("Palomar metadata minimum and local alignment passed at", sys.argv[1])
PY
