"""Rebuild both modules and check proof dependencies. See compare.sh for statement comparison."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

cfg = json.loads(Path("comparator.json").read_text())
targets = cfg["theorem_names"]
names = targets + ["Parity." + x for x in ("pair45", "tripleHalf", "quadruple13", "actual13",
    "below", "threshold", "paths", "actualLower", "oneLower", "longestOfOptimal")]
challenge, solution = [Path(cfg[key + "_module"] + ".lean").read_text()
                       for key in ("challenge", "solution")]
if challenge.count("by sorry") != len(targets):
    raise SystemExit("Unexpected Challenge holes")
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", solution):
    raise SystemExit("Unexpected proof token")
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
    for mod in ["Challenge", "Solution"]:
        subprocess.run(["lean", "--exitOnPanic", * (["-DwarningAsError=true"] if mod == "Solution" else []), "-o", str(Path(tmp)/(mod+".olean")),
                        mod+".lean"], check=True, env=env)
    audit = Path(tmp)/"Audit.lean"
    audit.write_text("import Solution\n" + "".join("#print axioms "+n+"\n" for n in names))
    log = subprocess.check_output(["lean", str(audit)], env=env, text=True)
    print(log, end="", flush=True)
    results = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    if [n for n, _ in results] != names or any(
        set(map(str.strip, a.split(","))) != set(cfg["permitted_axioms"]) for _, a in results
    ):
        raise SystemExit("Missing target or unexpected axiom")
