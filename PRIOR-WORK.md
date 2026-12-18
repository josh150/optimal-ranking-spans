# What does interaction order buy?

The scanner admits a decreasing score even at order one. Scaling a strict descent on a finite set to unit descent is easy. The question is how much **span** that normalization costs when each table reads at most j bits.

## Span and weight size

[Seipp, Pommerening, Röger and Helmert (2016)](https://ai.dmi.unibas.ch/papers/seipp-et-al-ijcai2016.pdf) already bound hill-climbing steps by the initial heuristic value minus its minimum (Theorem 1). Theorem 2 includes polynomial weight bounds among sufficient conditions for efficient planning. Theorem 9 establishes correlation complexity two for VisitAll. Its proof uses exponentially growing weights. A particular construction with large weights leaves open whether smaller scores work.

Their integer heuristics need a descending successor on alive non-goal states. We require a unit drop on every enabled move and include every legal start. Determinism makes the choice of successor immaterial here. The arithmetic distinction matters. For n ≥ 3 at order k, the rational optimum lies strictly between T and T+1, so integer-valued scores would need span at least T+1. No matching integer upper bound is claimed here.

[Dold and Helmert, Compact Representatives of Potential Heuristics (HSDIP 2026)](https://ai.dmi.unibas.ch/papers/dold-helmert-icaps2026wshsdip.pdf) impose unit gaps to preserve strict comparisons. Theorem 10 gives an equipotent reduction with finite integer weights bounded in absolute value by m^(m/2) for m nonzero weights. This addresses the size of a representative preserving comparisons. Here only edge comparisons are prescribed, and we minimize the difference between the extreme scores over all legal states.

## Dimension and flows

[Higher-Dimensional Potential Heuristics (2017)](https://ai.dmi.unibas.ch/papers/pommerening-et-al-aaai2017.pdf) uses weighted conjunctions. Expanding a table into assignment indicators gives the same features after conditioning on control. Counting a control literal can raise the dimension from j to j+1. Planning consistency caps the drop by action cost. We impose a lower bound on that drop.

[Dold and Helmert (2024)](https://ai.dmi.unibas.ch/papers/dold-helmert-icaps2024.pdf) give state criteria in Theorems 3 and 4 and a folded macro criterion in Theorem 5. Their Gray counters already show unbounded dimension requirements. [Corrêa, Dold and Helmert (2026)](https://ai.dmi.unibas.ch/papers/correa-et-al-icaps2026.pdf) develop the multilinear view of Boolean potentials. Parity cancellation and the table expansion are background here.

[Pommerening et al. (2015), Proposition 3](https://ai.dmi.unibas.ch/papers/pommerening-et-al-aaai2015.pdf) relate optimized potentials to the state-equation heuristic by LP duality. [Pommerening, Helmert and Bonet (2017)](https://ai.dmi.unibas.ch/papers/pommerening-et-al-icaps2017.pdf) interpret cost partitioning through synchronized abstraction flows. Agent 05 recognized a related obstruction in the scanner experiments.

For this scanner, let φ contain the control-conditioned feature indicators. Multiply each edge inequality by a nonnegative mass f. If the sum of f(s,t)(φ(s)−φ(t)) is the difference of two probability averages of φ, then the total edge mass is at most the span. Only these feature averages must match. The full states can differ. At increment entry, proper guard projections agree across parities. At order k their score contrast can instead be a constant independent of the counter. The [interval argument](ARGUMENT.md) eliminates that constant. Lean proves the inequalities directly without invoking an LP solver or a general duality theorem.

## Other comparisons

- [Cook et al. (2010)](https://www.microsoft.com/en-us/research/publication/ranking-function-synthesis-bit-vector-relations/) study ranking synthesis for bit-vector relations. Here feasibility holds throughout the hierarchy.
- [Guestrin et al. (2003)](https://ai.stanford.edu/~koller/Papers/Guestrin%2Bal:JAIR03.pdf) use local basis functions in approximate LPs for factored MDPs. The scanner has unit reward per move, no discount and a common ceiling across starts.
- [Schoenebeck (2008)](https://schoeneb.people.si.umich.edu/papers/Lasserre.pdf) studies Lasserre lower bounds for constraint satisfaction. Here the distributions are actual parity classes and every concrete edge inequality remains in force. The result concerns score order and makes no lower-bound claim for Lasserre or Sherali–Adams relaxations.

This targeted comparison found no earlier formula for the minimum span across all positive orders for these scanners. Priority remains open.
