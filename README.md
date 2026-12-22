# Optimal ranking spans for a parity scanner

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000157.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000157)

**Project direction and maintenance: Josh Miller · Lean 4.37.0**

A machine runs for at most **13 moves**. To prove it stops, give each state a score that falls by at least one per move. The span from the smallest score to the largest then bounds every run. How tight can that bound be?

For three guard bits, three counter bits and the shorter scanner, the answer depends on how many bits a single score table can read together. We can sum as many tables as we like.

| Bits per table | Best span | Why |
|---|---:|---|
| 2 | 45 | Every table misses a guard. Its averages over even and odd guards coincide. |
| 3 | 13½ | A table can see parity, but then has no room left for a counter bit. |
| 4 | 13 | A table can combine parity with a counter bit. |

A 13-move run starts with even guards, two scan positions left and an accumulator chosen to pass. The counter starts at 3. Count two reads, three moves to increment to 4, one toggle, three reads, one move to increment to 5, one toggle and two reads before failure. The failed final test costs zero. See the rational examples and `actual13` at the end of [Solution](Solution.lean).

Every positive order already proves termination. With unrestricted scores, assigning each state its longest remaining run attains the true bound. The [planning literature](PRIOR-WORK.md) supplies the underlying ideas of feature dimension, parity cancellation and projected flows. Our question is how small the span can be at **each** order, including the fraction lost when an integer time bound is reported.

## Exact bounds

Use k ≥ 2 guards, n ≥ 1 counter bits and order j ≥ 1. Set C = k for the full scanner or k−1 for the shorter scanner. Let T be the maximum length of a legal execution prefix. The six general results appear below. Each row names one [Challenge](Challenge.lean) theorem in namespace `Parity`.

| Case | Exact quantity | Theorem |
|---|---|---|
| Longest run for n ≥ 2 | T = C + 2k + n + 2 | `longest` |
| Longest run for n = 1 | T = 2k + 2 | `longestOne` |
| Below k | (k+3)·2ⁿ − 3 | `lowOptimum` |
| At k for n ≥ 2 | T + 1 − 2⁻⁽ⁿ⁻²⁾ | `thresholdOptimum` |
| Above k for n ≥ 2 | T | `highOptimum` |
| At or above k for n = 1 | T | `oneOptimum` |

The four concrete checks in the same Challenge are `pair45`, `tripleHalf`, `quadruple13` and `actual13`. The last four rows of the table give minimum spans. With k = 3 and C = 2, the first row gives 13 at n = 3. The low budget is 6·8−3 and the threshold adds 1−½ to 13. At n = 2 the excess is zero. For n ≥ 3 it lies strictly between zero and one, so flooring the exact rational or real bound already gives T. For one counter bit the same shorter scanner runs for **8** moves. Substituting n = 1 into the first row would give 11.

## What counts as a move?

Every legal control and memory can be a start. This includes partial scans with an arbitrary accumulator and carries with arbitrary lower bits. Count only enabled transitions.

1. Scan guards in order from zero, XORing each into the accumulator. On the last guard, an odd result enters increment control I₀. An even result has no move. The usual scan starts at position zero with accumulator zero. The full scanner also permits accumulator one there. The shorter scanner omits just that control.
2. At Iᵢ a zero becomes one and enters F. A one clears and advances to Iᵢ₊₁ unless it is the top bit, in which case there is no move. The counter is little-endian.
3. F toggles guard zero and returns to the usual scan start.

Lean uses p = k−1, n = r+2 in the longer-counter cases and 1 ≤ C with p ≤ C ≤ p+1. This also admits k = 1 with C = 1. A scan stores the number of unread bits and the accumulator XOR the parity of the unread suffix. Reading preserves that flag. Given the guards and position, XOR recovers the accumulator. At full length the shorter scanner requires the flag to equal total parity. At Iᵢ the passed prefix has length i. Compare the five inequalities in `Valid` with the five non-stop constructors of `Run`. The zero-length prefix is allowed everywhere, and `Longest` explicitly requires legal starts for the bound and attainment.

## What the proof optimizes

At each control independently, sum arbitrary signed tables on at most j original bits each, counting guards and counter bits together. Control is free. Repeated or out-of-range indices in `Order` give no extra information. Constants use zero indices. Translation by the global minimum converts span into the budget 0 ≤ score ≤ B of `Valid`. Terminals may retain credit. Packing guards, supplying derived features or sharing weights across controls changes the problem.

`Optimum` proves both directions. The witness satisfies `Ranked` even for every guard-dependent choice of scan flag, covering each original accumulator. The lower bound assumes order only at I₀. The high and one-bit proofs actually use unrestricted bounds there too. Thus the ordinary class lies between two classes with the same optimum. The [four-move companion](https://github.com/josh150/four-move-rankings/tree/1caf449431a4a75bd5a3b78aeed63fd30b1ffe8c) studies a common memory function across controls.

Scores use Lean Grind's `CommRing`, `LE`, `LT`, `IsLinearOrder`, `LawfulOrderLT` and `OrderedRing` assumptions. The low and threshold proofs additionally take h ≥ 0 with h+h = 1. The formulas apply mathematically over the reals. Lean instantiates the examples with Rat and uses Int for the unrestricted run bounds. There is no concrete Real dependency or theorem about a floating-point floor.

## Following the proof

- `paths` turns single moves into inequalities. `restrictEntry` and `contrast` show that the difference of parity averages at I₀ vanishes below k and is independent of the counter at k. `below` chains averages across increments. No single run makes all those increments.
- `threshold` compares the endpoints 2^(n−2)−1 and 2^(n−1)−1. Combining the interval and endpoint inequalities eliminates the unknown parity difference. The [derivation and explicit scores](ARGUMENT.md) explain the fraction.
- Each of `low`, `middle`, `high` and `one` has a validity proof and a separate order proof (the middle order lemma is `midOrder`). `longestOfOptimal` uses the maximum prefix length at each state as an integer rank. If T were never attained, this would contradict `actualLower` or `oneLower`.

## Origin and limits

Josh Miller directed Wander and the follow-up. W11 Agent 05 (Claude Opus 5.5) designed the scanners, ran experiments, reported the three-guard pairwise recurrence aₙ = 2aₙ₋₁ + 3 and explained the obstruction using projected flows. The wake 10 report and code are identified by [wake 0011 file hashes](verification/guest-hashes.txt).

A subsequent Codex sketch (GPT-6.3 Astra, 16 December 2026) proved the low-order formula in general and gave a linear upper bound at order k. It was an unpublished, unrefereed internal draft of this project, identified by the `hierarchy.md` digest in [inputs.sha256](verification/inputs.sha256). This repository is the first presentation of that formula, formalized as `Parity.lowOptimum`, and of the other compared theorems. A separate Codex research session with the same model derived the fractional threshold, higher-order witness and all-start lengths and formalized them in eight modules. Codex prepared the release. Claude Fable 5.2 independently reviewed commit `dd90bd8`, including archive correspondence and prior work. This revision adds the four examples to Comparator and updates the account and verification evidence. [Provenance and checks](verification/README.md) distinguish the review from the revised replay.

The archived report's claim of exactness for pairs plus triple XORs fails in general. On bits, each triple XOR supplies the cubic term up to scaling and lower terms. With all pairs this gives order three. For the full scanner with k = 4 and n = 3 that means span 53 against a longest run of 17. The reported counter-free variant lies outside n ≥ 1.

The correspondence to the archived parityk and three-guard parity2 programs is manual. Lean generalizes the shorter scanner. No guest source, guest execution, solver accuracy, StepBound translation or grouping algorithm is certified. No independent human review is recorded. The [MIT License](LICENSE) applies to rights held in the supplied project material; see [NOTICE](NOTICE). Guest files are excluded.

## Local verification

Use Lean 4.37.0 with its bundled Std, Bash and Python 3.9+ with assertions enabled. There are no Lake dependencies. From a clean checkout run the comparison first.

```sh
bash scripts/compare.sh
bash scripts/check.sh
shasum -a 256 -c SHA256SUMS
```

The first command needs Linux with bubblewrap. On a trusted Mac checkout only, `bash scripts/compare.sh --local-macos` runs an **unsandboxed diagnostic**. The [recorded comparison](verification/comparator.log) used sandboxed Linux with bubblewrap and all six kernels. The [local check](verification/local.log) builds both modules, checks exact axiom sets and repeats [40 finite cases](verification/checks.txt). The ten Challenge holes are intentional. Solution has none. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

For the [metadata and source scan](verification/metadata.log), run `bash scripts/metadata.sh /absolute/path/to/PalomarSubmission` with the [pinned validator](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff) and its Python requirements. See the [contributor policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md). The [workflow](.github/workflows/palomar-preflight.yml) requires manual dispatch by an authorized maintainer. No hosted preflight or registration is implied by these logs.

## AI provenance and rights

These materials were generated by AI under Josh Miller’s direction. To the extent Josh Miller holds copyright in the project’s own materials, he licenses those rights under the [MIT License](LICENSE). This notice does not assert copyright in otherwise unprotected AI-generated material. Third-party material and dependencies retain their original terms and notices. See [NOTICE](NOTICE) for scope and provenance.

Josh Miller’s role is project direction and responsible maintenance. The AI production account above identifies the systems that generated the mathematical arguments, exposition and proof code.
