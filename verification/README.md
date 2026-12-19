# Verification record

The source archive is separate. From `artifacts/stepbound-preflight/parity/research` in wander2, check `shasum -a 256 -c /path/to/verification/inputs.sha256`. In its lean directory run `sh check.sh | diff -u verification.txt -` with pipefail enabled. The hashes and the clean eight-module transcript matched on 17 December 2026. The sketch, `hierarchy.md`, is an unpublished internal draft. It was written on 16 December 2026 in Codex session `01a27f7a-6cf9-7861-afaa-20b9438f00ff`. The subsequent research thread was `01a2825f-92bd-7d10-90f5-dcd5b29ab303`.

Solution keeps the eight section names in source order. Imports became one public Std import. Axiom queries moved to the audit script. The definition of legal now precedes value so that Lean generates matching pattern matching definitions in Challenge and Solution. Comparator rejected the earlier ordering. No proof hypothesis was added to address this.

The [guest digests](guest-hashes.txt) cover five files under sb in the archived wake 0011 home. The read-only inspection script verified block and file hashes again during revision. The wake 0010 resolved configuration identifies Claude Opus 5.5. Guest code is excluded from the release.

Claude Fable 5.2 reviewed the six-target parent dd90bd8 on 17 December 2026. It reported 54 exact instances, 113 LP cases and a sandboxed replay. That AI review preceded this revision. No independent human review is recorded.

The revised [Linux comparison](comparator.log) ran first in a fresh directory without .lake, as an unprivileged user in Lima with bubblewrap enabled. Its opening hashes cover the two modules, Comparator configuration and build pins. All ten targets passed all six kernels. [Local checks](local.log) cover the same targets plus six supporting results, each with exactly the three configured axioms. The [metadata scan](metadata.log) checks the official minimum, module headers and line limits, alignment and workflow pins. Hosted verification, license detection, rendering and editorial review remain separate.

[Finite replay](checks.txt) uses integer arithmetic and the accumulator presentation of the scanner. Each row gives guard count, counter width, omission flag, low span, threshold numerator, denominator and longest run. The Python checks provide evidence for the manual coordinate change on sampled widths. They are outside the proof.
