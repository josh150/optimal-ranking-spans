# Verification record

The source archive is separate. From `artifacts/stepbound-preflight/parity/research` in wander2, check `shasum -a 256 -c /path/to/verification/inputs.sha256`. In its lean directory run `sh check.sh | diff -u verification.txt -` with pipefail enabled. The hashes and the clean eight-module transcript matched on 17 December 2026. The local research thread was `01a2825f-92bd-7d10-90f5-dcd5b29ab303`.

Solution keeps the eight section names in source order. Imports became one public Std import. Axiom queries moved to the audit script. The definition of legal now precedes value so that Lean generates matching pattern matching definitions in Challenge and Solution. Comparator rejected the earlier ordering. No proof hypothesis was added to address this.

The final macOS run started without a Lake build directory. See [comparison](comparator.log), [exact dependency checks](local.log) and [metadata](metadata.log). Each of the six targets, four examples and six intermediate results has exactly the three configured axioms. The example declarations are checked locally outside the six Comparator targets. The metadata script checks the official minimum, module headers and line limits, local alignment and workflow pins. Hosted verification, license detection, rendering and editorial review remain separate.

[Finite replay](checks.txt) uses integer arithmetic and the accumulator presentation of the scanner. Each row gives guard count, counter width, omission flag, low span, threshold numerator, denominator and longest run. The Python checks provide evidence for the manual coordinate change on sampled widths. They are outside the proof.
