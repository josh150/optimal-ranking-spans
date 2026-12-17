# How the bounds meet

Adapted from the subsequent Wander research note. Use the [machine conventions](README.md) with S the ordinary scan start, E the even-guard indicator and j here the zero-based scan position. The first argument averages at ordinary scan entry. Lean moves that comparison to increment entry. Thus no order assumption at S is needed.

## Orders below k

At S and fixed d the two parity means agree termwise. Flip any guard outside the term to pair the two classes, leaving all counter arguments fixed. The following informal argument needs equality of means only at S. Lean proves the separate version at I₀. Start at F with uniform even guards and d=0. After one edge average over odd guards at S. For d<2^n−1 each return takes k+2+t(d) edges where t counts trailing ones. The flip gives uniform even guards at d+1. Replace their mean with the odd mean and continue telescoping inequalities. This joins scores, never executions. At the final counter add k+n−1. The successful carries sum to 2^n−1−n by telescoping popcount changes 1−t. Thus the initial and terminal means differ by at least

    1 + (k+2)(2^n−1) + 2^n−1−n + k+n−1 = B = (k+3)2^n−3.

For attainment put wᵢ=(k+3)2^i−1, Wᵢ the weighted sum of bits from i upward. Use F=B−W₀, scanner B−1−j−W₀ and Iᵢ=B+1−wᵢ−Wᵢ. Flip and scan lose one, including entry to I₀. Carry loses wᵢ₊₁−2wᵢ=1. Writing loses one plus the lower set-bit weights. At all ones the minima are n+k at F, n+k−1−j on scan and n−1−i on increment. Maximum B occurs at F with d=0. This confirms the previous sketch.

## Concrete maximum and an order k+1 certificate

For n≥2 begin with even guard and a successful scan of length C. Use (0,1) if present, otherwise choose a at j=1 to accept the suffix. Start d=2^(n−1)−1. Two increments cost n and 1, with two flips, a full odd scan and a final even failure. This realizes T. For n=1 start at F with even guard and zero counter, taking 1+k+1+1+k−1 moves.

Here is a matching upper certificate for n≥2. Let u count ones below the top bit and bᵢ count ones strictly below i.

    F       k + E(k+2+u)
    Iᵢ odd  k+1+u
    Iᵢ even 2k+3+(n−1−i)+bᵢ

For each scanner let success mean a XOR parity of the unscanned suffix equals one. On success use k−j+I₀, otherwise k−j−1. Success depends only on guards, so expanding each case needs at most k guards and one counter bit. Scan edges lose one, as do flips by substitution at S. Odd carries decrease u by one. Even carries preserve b on advancing because the bit is cleared. Odd writes go to F=k. For even writes the new u is at most bᵢ+n−1−i, giving the required drop. All scores are nonnegative. The largest I score is 2k+n+2 and successful even scans add at most C. Odd scans add at most k to k+n. F also fits. This proves T and improves the counter-forgetting bound (which itself follows from at most three scans, two increments and two flips).

For n=1 use the following order-k scores with z=(k+1)(1−d).

    F       k+z+E
    I₀      z+E
    scan    k−j+z + (E on success, −1 on failure)

The case distinction involves only guard bits. A write from zero loses one, a flip loses one for either parity, and the preserved success test gives unit scan drops. The scores lie in [0,2k+2].

## Why order k costs a fraction

Write L = 2^(n−2) and α = 1−1/L.

Assume n≥2. At I₀ let X(d) be the odd mean. The even mean is X(d)+D with D **constant in d**. Only a term seeing every guard can distinguish the classes and it has no slot left for a counter bit. If M is global range after normalization, then

    M ≥ C + D + X(d)  for every d.

Indeed every even string admits a successful C-step predecessor scan as above. The predecessor control may depend on the string, since M is global. For each successful increment, following even guards from I₀ through the flip and the next odd scan gives

    X(d) ≥ X(d+1) + t(d) − δ,    δ = D−k−2.

At m=2L−1 the odd run from I₀ takes n increment edges, a flip and k−1 failed scan edges. Thus X(m)≥n+k. On [L−1,m) the sum of t is L−1 by the popcount difference of one. Hence X(L−1)≥X(m)+L(α−δ). Combining both choices of d,

    M ≥ T + δ + max(0,L(α−δ)) ≥ T + α.

This works at L=1 as well. No averaging assumption at other controls or constraint on signs of coefficients is needed.

### Matching order-k scores

Define ε=1/L, D=k+2+α, cᵢ=(2^i−1)ε, and

    P = α + 1−d_top + Σ_{i=0}^{n−2} (1−2^i ε)dᵢ.

Thus α≤P≤n−1 by geometric summation. Even the top coefficient is 1−2^(n−1)ε=−1. Use

    F       k + P−α + ED
    Iᵢ      k+1 + P−cᵢ + ED
    scan    k−j + P + (k+1+ED on success, −1−α on failure).

Only the guard-only part branches. In particular no product of P and parity is needed. Scan edges lose one. At F with even guards the successor has score 2k+1+P and with odd guards k−1+P−α. Both drops are one. On carry the lost coefficient plus cᵢ₊₁−cᵢ equals one. On write the coefficient plus cᵢ equals α, also giving unit loss. Since cᵢ≤1+α, scores are nonnegative and a failed last scan attains zero at minimum P. The even I maximum is k+n+D, extended by at most C. The odd I maximum is k+n, extended by at most k. Failed scans and F are smaller. Thus the range is T+α.

An observation about the displayed witness, outside the formal claims, is that the threshold rank loses **exactly** one on every enabled edge. The fractional gap comes from terminal offsets. For n≥3 integer-valued order-k scores cannot have range T, even though the real certificate proves T steps after flooring. Rounding scores pointwise need not preserve degree.
