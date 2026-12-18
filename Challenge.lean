module

public import Std

@[expose] public section
open Lean Grind Std
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast
namespace Parity
/-! There are k = p+1 guards, n counter bits and interaction order j.
C is k or k−1 and positive. For n ≥ 2 write n = r+2. -/

/-- A bit string, least significant bit first for counters. -/
abbrev Bits := List Bool

/-- XOR of all bits, true for odd parity. -/
def par : Bits → Bool
  | [] => false
  | b :: s => b ^^ par s

/-- A function of guards and counter, in that order. -/
abbrev Table (R : Type) := Bits → Bits → R

-- Coordinate changes: the scan control records remaining bits and
-- accumulator XOR parity of the remaining suffix (invariant on scan).
-- The increment control is the length of the already passed prefix.

/-- Toggle guard zero, leaving the empty list unchanged. -/
def flip : Bits → Bits
  | [] => []
  | b::s => (!b)::s

/-- A scan has l unread bits. Beyond C the success flag must equal total parity. -/
def allowed (p C l : Nat) (b : Bool) (g : Bits) :=
  1 ≤ l ∧ l ≤ p+1 ∧ (l ≤ C ∨ b = par g)

/-- Values at scans, increments (split counter) and the guard toggle. -/
structure Score (R : Type) where
  scan : Nat → Bool → Table R
  inc : Bits → Bits → Bits → R -- guard, low prefix, unread suffix
  turn : Table R

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Score at the first increment, before any carry. -/
def entry (S : Score R) : Table R := fun g d => S.inc g [] d

/-- Require n ≥ 1 and positive C equal to k or k−1, where k = p+1.
Every legal score lies in [0,B]. Every enabled edge loses at least one. -/
structure Valid (p n C : Nat) (B : R) (S : Score R) : Prop where
  /-- At least one counter bit. -/
  count : 1 ≤ n
  /-- Both scanner variants require positive C. -/
  variant : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1
  /-- Include every allowed flag, even on a failing final scan. -/
  scanRange : ∀ g d l b, List.length g=p+1 → List.length d=n → allowed p C l b g →
    0 ≤ S.scan l b g d ∧ S.scan l b g d ≤ B
  /-- Include arbitrary passed bits and a nonempty unread suffix. -/
  incRange : ∀ g a d, List.length g=p+1 → List.length a+List.length d=n → d≠[] →
    0 ≤ S.inc g a d ∧ S.inc g a d ≤ B
  /-- Bound the toggle score for every memory. -/
  turnRange : ∀ g d, List.length g=p+1 → List.length d=n →
    0 ≤ S.turn g d ∧ S.turn g d ≤ B
  /-- Read a nonfinal guard and preserve the success flag. -/
  read : ∀ g d l b, List.length g=p+1 → List.length d=n → allowed p C (l+1) b g →
    1 ≤ l → S.scan (l+1) b g d ≥ S.scan l b g d + 1
  /-- A successful last test enters the first increment. -/
  pass : ∀ g d, List.length g=p+1 → List.length d=n →
    S.scan 1 true g d ≥ entry S g d + 1
  /-- Clear a one and continue only if another bit remains. -/
  carry : ∀ g a d, List.length g=p+1 → List.length a+1+List.length d=n → d≠[] →
    S.inc g a (true::d) ≥ S.inc g (a++[false]) d + 1
  /-- Set a zero and proceed to the toggle. -/
  write : ∀ g a d, List.length g=p+1 → List.length a+1+List.length d=n →
    S.inc g a (false::d) ≥ S.turn g (a++true::d) + 1
  /-- Flip guard zero and restart with accumulator zero. -/
  toggle : ∀ g d, List.length g=p+1 → List.length d=n →
    S.turn g d ≥ S.scan (p+1) (par (flip g)) (flip g) d + 1

/-- The strings coincide at every listed index, with absent entries read as none. -/
def Agree (is : List Nat) (a b : Bits) := ∀ i ∈ is, a[i]? = b[i]?

-- Finite sums of arbitrary functions on listed original coordinates.
-- Values off the fixed-width domain have no effect.

/-- Sums of tables each reading at most r original coordinates across both strings. -/
inductive Order (p n r : Nat) : Table R → Prop
  | factor {f : Table R} (gs ds : List Nat) (size : gs.length+ds.length ≤ r)
      (dep : ∀ g d g' d' : Bits, g.length=p+1 → d.length=n →
        g'.length=p+1 → d'.length=n → Agree gs g g' → Agree ds d d' → f g d=f g' d') :
      Order p n r f
  | add {f g} : Order p n r f → Order p n r g → Order p n r (fun a d => f a d+g a d)

/-- Order r at each control, including every guard-dependent choice of scan flag. -/
def Ranked (p n r : Nat) (S : Score R) :=
  Order p n r S.turn ∧
  (∀ i : Nat, i<n → Order p n r (fun g d => S.inc g (d.take i) (d.drop i))) ∧
  (∀ l (b : Bits → Bool), Order p n r (fun g d => S.scan l (b g) g d))

variable {p C n r j : Nat} {h : R}

-- Attainment even with arbitrary guard-dependent scan reindexing.
-- Necessity even with the degree restriction only at I₀.

/-- Some order-j score at every control fits this common budget.
Every valid score of order j at increment entry alone needs at least this budget,
even if its scores at the other controls are unrestricted. -/
def Optimum (p n C j : Nat) (value : R) : Prop :=
  (∃ S : Score R, Valid p n C value S ∧ Ranked p n j S) ∧
  (∀ (S : Score R) (B : R), Valid p n C B S → Order p n j (entry S) → value ≤ B)

/-- For 1 ≤ j < k and n ≥ 1 the minimum span is (k+3)·2ⁿ − 3. -/
theorem lowOptimum (hh : h+h=1) (hp : 0 ≤ h) (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1)
    (hn : 1 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ p) :
    Optimum p n C j (((p:R)+4)*2^n-3) := by sorry

/-- For j = k and n = r+2 the minimum is T + 1 − hʳ, with h a half. -/
theorem thresholdOptimum (hh : h+h=1) (hp : 0 ≤ h) (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Optimum p (r+2) C (p+1) ((C:R)+2*p+r+6+(1-h^r)) := by sorry

/-- For j > k and n = r+2 the minimum is T = C + 2k + n + 2. -/
theorem highOptimum (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) (hj : p+2 ≤ j) :
    Optimum p (r+2) C j ((C:R)+2*p+r+6) := by sorry

/-- For n = 1 and j ≥ k the minimum is T = 2k + 2. -/
theorem oneOptimum (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) (hj : p+1 ≤ j) :
    Optimum p 1 C j (2*(p:R)+4) := by sorry

end Parity

namespace Parity

/-- A scan, increment or toggle with its memory. Widths are checked separately. -/
inductive State where
  | scan (l : Nat) (ok : Bool) (g d : Bits)
  | inc (g a d : Bits)
  | turn (g d : Bits)
open State

-- An execution prefix. No edge for a failed final read or top carry.

/-- A finite prefix of exactly the specified length. Stopping early is permitted. -/
inductive Run (p n C : Nat) : State → Nat → Prop where
  | stop (s) : Run p n C s 0
  | read {g d : Bits} {l b t} : g.length=p+1 → d.length=n →
      allowed p C (l+1) b g → 1 ≤ l → Run p n C (scan l b g d) t →
      Run p n C (scan (l+1) b g d) (t+1)
  | pass {g d : Bits} {t} : g.length=p+1 → d.length=n →
      Run p n C (inc g [] d) t → Run p n C (scan 1 true g d) (t+1)
  | carry {g a d : Bits} {t} : g.length=p+1 → a.length+1+d.length=n → d≠[] →
      Run p n C (inc g (a++[false]) d) t → Run p n C (inc g a (true::d)) (t+1)
  | write {g a d : Bits} {t} : g.length=p+1 → a.length+1+d.length=n →
      Run p n C (turn g (a++true::d)) t → Run p n C (inc g a (false::d)) (t+1)
  | toggle {g d : Bits} {t} : g.length=p+1 → d.length=n →
      Run p n C (scan (p+1) (par (flip g)) (flip g) d) t → Run p n C (turn g d) (t+1)

/-- All allowed starting configurations, including arbitrary passed counter bits. -/
def legal (p n C : Nat) : State → Prop
  | scan l b g d => g.length=p+1 ∧ d.length=n ∧ allowed p C l b g
  | inc g a d => g.length=p+1 ∧ a.length+d.length=n ∧ d≠[]
  | turn g d => g.length=p+1 ∧ d.length=n

/-- A uniform bound on legal prefixes together with a legal prefix attaining it. -/
def Longest (p n C T : Nat) :=
  (∀ s t, legal p n C s → Run p n C s t → t ≤ T) ∧
  ∃ s, legal p n C s ∧ Run p n C s T

variable {p C : Nat}

/-- For n = r+2 the longest legal prefix has T = C + 2k + n + 2 moves. -/
theorem longest {r : Nat} (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Longest p (r+2) C (C+2*p+r+6) := by sorry

/-- For n = 1 either scanner has longest run T = 2k + 2. -/
theorem longestOne (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Longest p 1 C (2*p+4) := by sorry

/-- Shorter scanner with k = n = 3. Pair tables require span 45. -/
theorem pair45 : Optimum 2 3 2 2 (45 : Rat) := by sorry

/-- Shorter scanner with k = n = 3. Triple tables require span 27/2. -/
theorem tripleHalf : Optimum 2 3 2 3 (27/2 : Rat) := by sorry

/-- Shorter scanner with k = n = 3. Four-bit tables attain the minimum span 13. -/
theorem quadruple13 : Optimum 2 3 2 4 (13 : Rat) := by sorry

/-- Shorter scanner with k = n = 3. The longest run takes 13 moves. -/
theorem actual13 : Longest 2 3 2 13 := by sorry

end Parity
