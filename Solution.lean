module

public import Std

@[expose] public section

/- Parity -/

/- Little endian counters. A successful increment clears t low ones and
sets the following zero. A top one has no outgoing carry edge. -/
open Lean Grind Std
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast
namespace Parity
abbrev Bits := List Bool
def fill (b : Bool) (n : Nat) (s : Bits := []) := List.replicate n b ++ s
def par : Bits → Bool
  | [] => false
  | b :: s => b ^^ par s

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

-- All arguments are uniform in the ordered scalar ring. h denotes 1/2.
def avg (h : R) : Nat → (Bits → R) → R
  | 0, f => f []
  | n+1, f => h * (avg h n (fun s => f (false::s)) + avg h n (fun s => f (true::s)))

theorem avg_add (h : R) (n : Nat) (f g : Bits → R) :
    avg h n (fun s => f s + g s) = avg h n f + avg h n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; grind

theorem avg_const {h : R} (hh : h+h=1) (n : Nat) (c : R) :
    avg h n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih]
    have e := congrArg (fun z => z*c) hh
    grind

theorem avg_le {h : R} (hp : 0 ≤ h) (n : Nat) (f g : Bits → R)
    (H : ∀ s, List.length s = n → f s ≤ g s) : avg h n f ≤ avg h n g := by
  induction n generalizing f g with
  | zero => exact H [] rfl
  | succ n ih =>
    simp only [avg]
    apply OrderedRing.mul_le_mul_of_nonneg_left _ hp
    have step (b : Bool) := ih (fun s => f (b::s)) (fun s => g (b::s))
      (by intro s hs; exact H _ (by simp [hs]))
    have := step false
    have := step true
    grind

def guard (b : Bool) (s : Bits) := (b ^^ par s) :: s
def mean (h : R) (p : Nat) (f : Bits → R) (b : Bool) :=
  avg h p (fun s => f (guard b s))

-- Blind i means that the table ignores bit i. Each branch may
-- itself be a different table of the remaining coordinates.
def Blind : Nat → (Bits → R) → Prop
  | 0, f => ∀ s, f (false::s) = f (true::s)
  | i+1, f => ∀ b : Bool, Blind i (fun s => f (b::s))

theorem blindMean (h : R) (p i : Nat) (f : Bits → R) (hi : i ≤ p) (hf : Blind i f) :
    mean h p f false = mean h p f true := by
  cases i with
  | zero =>
    unfold mean
    congr 1
    funext s
    unfold guard
    cases par s <;> simp [hf s]
  | succ i =>
    cases p with
    | zero => omega
    | succ p =>
      have split (b : Bool) : mean h (p+1) f b =
          h * (mean h p (fun s => f (s.headD false :: false :: s.tail)) b +
               mean h p (fun s => f (s.headD false :: true :: s.tail)) (!b)) := by
        simp [mean, avg, guard, par]
      rw [split,split]
      cases i with
      | zero =>
        have e : (fun s : Bits => f (s.headD false :: false :: s.tail)) =
                 (fun s : Bits => f (s.headD false :: true :: s.tail)) := by
          funext s; exact hf _ _
        rw [e]; simp; grind
      | succ i =>
        have aux (b : Bool) := blindMean h p (i+1)
          (fun s => f (s.headD false :: b :: s.tail)) (by omega) (by
            intro a; exact hf a b)
        simp only [Bool.not_false, Bool.not_true, aux]
termination_by p

abbrev Table (R : Type) := Bits → Bits → R

-- A relaxation of the order bound. A term can use arbitrary counter
-- coordinates when it misses a guard. Full guard terms at threshold
-- cannot see any counter coordinate.
inductive Local (p : Nat) (top : Bool) : Table R → Prop
  | miss {f} (i : Nat) (hi : i ≤ p) (blind : ∀ d, Blind i (fun g => f g d)) : Local p top f
  | whole (f : Bits → R) (yes : top = true) : Local p top (fun g _ => f g)
  | add {f g} : Local p top f → Local p top g → Local p top (fun a d => f a d + g a d)

def M (h : R) (p : Nat) (f : Table R) (b : Bool) (d : Bits) :=
  mean h p (fun g => f g d) b

theorem contrast {p top} {f : Table R} (hf : Local p top f) (h : R) :
    ∃ D : R, (top = false → D = 0) ∧ ∀ d, M h p f false d = M h p f true d + D := by
  induction hf with
  | @miss f i hi blind =>
    exact ⟨0, fun _ => rfl, fun d => by
      unfold M; rw [blindMean h p i _ hi (blind d)]; grind⟩
  | whole f yes =>
    exact ⟨mean h p f false - mean h p f true, by simp [yes], fun d => by unfold M; grind⟩
  | @add f g _ _ ih jh =>
    obtain ⟨a,ha,fa⟩ := ih
    obtain ⟨b,hb,fb⟩ := jh
    refine ⟨a+b, by grind, fun d => ?_⟩
    have x := fa d
    have y := fb d
    unfold M mean at *
    simp only [avg_add]
    grind

-- A block from 00...0 to 11...1, with an arbitrary frozen high suffix.
def Jump (n : Nat) (X : Bits → R) (A : R) : Prop :=
  ∀ t s, t + 1 + List.length s = n →
    X (fill true t (false::s)) ≥ X (fill false t (true::s)) + A + (t:R)

theorem fillLast (b : Bool) (n : Nat) (s : Bits) :
    fill b (n+1) s = fill b n (b::s) := by
  unfold fill
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem block {n : Nat} {X : Bits → R} {A : R} (J : Jump n X A)
    (r : Nat) (s : Bits) (hr : r+s.length=n) :
    X (fill false r s) ≥ X (fill true r s) + ((2:R)^r-1)*(A+1) - (r:R) := by
  induction r generalizing s with
  | zero => simp [fill]; grind
  | succ r ih =>
    have a := ih (false::s) (by simp; omega)
    have b := ih (true::s) (by simp; omega)
    have c := J r s hr
    rw [fillLast,fillLast, Semiring.pow_succ]
    grind

-- These conditions concern only actual paths to/from I₀. B is a
-- normalized upper bound. k=p+1 and C is the longest successful
-- even predecessor scan (k or k-1).
structure Paths (p n C : Nat) (B : R) (F : Table R) : Prop where
  start : ∀ s, List.length s = p →
    B ≥ F (guard true s) (fill false n) + (p:R)+2
  endOdd : ∀ s, List.length s = p →
    F (guard true s) (fill true n) ≥ (n:R)-1
  before : ∀ s d, List.length s = p → List.length d = n →
    B ≥ F (guard false s) d + (C:R)
  cycle : ∀ t u s, t+1+List.length u=n → List.length s=p →
    F (guard false s) (fill true t (false::u)) ≥
    F (guard true s) (fill false t (true::u)) + (p:R)+3+(t:R)
  finish : ∀ s, List.length s = p →
    F (guard true s) (fill true (n-1) [false]) ≥ (n:R)+(p:R)+1

theorem liftBound {h : R} (hh : h+h=1) (hp : 0 ≤ h) {p : Nat}
    (f g : Bits → R) (c : R) (H : ∀ s, List.length s = p → f s ≥ g s + c) :
    avg h p f ≥ avg h p g + c := by
  have a := avg_le hp p (fun s => g s + c) f H
  rwa [avg_add, avg_const hh] at a

variable {p n C : Nat} {B h : R} {F : Table R}

theorem transfer {D : R} (P : Paths p n C B F) (hh : h+h=1) (hp : 0 ≤ h)
    (e : ∀ d, M h p F false d = M h p F true d + D) :
    Jump n (M h p F true) ((p:R)+3-D) := by
  intro t u hu
  have a := liftBound hh hp (p:=p)
    (fun s => F (guard false s) (fill true t (false::u)))
    (fun s => F (guard true s) (fill false t (true::u))) ((p:R)+3+t)
    (by intro s hs; have := P.cycle t u s hu hs; grind)
  have b := e (fill true t (false::u))
  unfold M mean at *
  grind

theorem below (P : Paths p n C B F) (hf : Local p false F)
    (hh : h+h=1) (hp : 0 ≤ h) : B ≥ ((p:R)+4)*2^n-3 := by
  obtain ⟨D,z,e⟩ := contrast hf h
  specialize z rfl
  subst D
  have w := block (transfer P hh hp e) n [] (by simp)
  have a := liftBound hh hp (p:=p) (fun _ => B) (fun s => F (guard true s) (fill false n))
    ((p:R)+2) (by intro s hs; have := P.start s hs; grind)
  have b := avg_le hp p (fun _ => (n:R)-1) _ P.endOdd
  rw [avg_const hh] at a b
  unfold M mean at w
  grind

-- n=r+2. Keep the conclusion denominator-free, including when r=0.
theorem threshold {r : Nat} (P : Paths p (r+2) C B F) (hf : Local p true F)
    (hh : h+h=1) (hp : 0 ≤ h) :
    (2:R)^r * (B - ((C:R)+2*p+r+6)) ≥ (2:R)^r-1 := by
  obtain ⟨D,_,e⟩ := contrast hf h
  have J := transfer P hh hp e
  have w := block J r [true,false] (by simp)
  have j := J r [false] rfl
  have a (d : Bits) (hd : d.length=r+2) :
      B ≥ M h p F true d + D + (C:R) := by
    have b := liftBound hh hp (p:=p) (fun _ => B) (fun s => F (guard false s) d)
      (C:R) (fun s hs => P.before s d hs hd)
    rw [avg_const hh] at b
    rw [← e d]
    exact b
  have first := a (fill true r [false,false]) (by simp [fill])
  have last := a (fill true r [true,false]) (by simp [fill])
  have q := avg_le hp p (fun _ => ((r+2:Nat):R)+p+1) _ P.finish
  rw [avg_const hh] at q
  change M h p F true (fill true (r+1) [false]) ≥ _ at q
  rw [fillLast] at q
  have base : B ≥ ((r:R)+2+p+1) + D + C := by grind
  have pos : (0:R) ≤ 2^r-1 := by
    clear P hf J w j a first last q base
    induction r with
    | zero => grind
    | succ i ih => rw [Semiring.pow_succ]; grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left base pos
  grind

end Parity

/- Machine -/
open Lean Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
namespace Parity

-- Coordinate changes: the scan control records remaining bits and
-- accumulator XOR parity of the remaining suffix (invariant on scan).
-- The increment control is the length of the already passed prefix.
def flip : Bits → Bits
  | [] => []
  | b::s => (!b)::s

theorem guardPar (b : Bool) (s : Bits) : par (guard b s) = b := by
  simp [guard, par]

theorem guardFlip (b : Bool) (s : Bits) : flip (guard b s) = guard (!b) s := by
  simp [guard, flip]

def allowed (p C l : Nat) (b : Bool) (g : Bits) :=
  1 ≤ l ∧ l ≤ p+1 ∧ (l ≤ C ∨ b = par g)

structure Score (R : Type) where
  scan : Nat → Bool → Table R
  inc : Bits → Bits → Bits → R -- guard, low prefix, unread suffix
  turn : Table R

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def entry (S : Score R) : Table R := fun g d => S.inc g [] d

structure Valid (p n C : Nat) (B : R) (S : Score R) : Prop where
  count : 1 ≤ n
  variant : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1
  scanRange : ∀ g d l b, List.length g=p+1 → List.length d=n → allowed p C l b g →
    0 ≤ S.scan l b g d ∧ S.scan l b g d ≤ B
  incRange : ∀ g a d, List.length g=p+1 → List.length a+List.length d=n → d≠[] →
    0 ≤ S.inc g a d ∧ S.inc g a d ≤ B
  turnRange : ∀ g d, List.length g=p+1 → List.length d=n →
    0 ≤ S.turn g d ∧ S.turn g d ≤ B
  read : ∀ g d l b, List.length g=p+1 → List.length d=n → allowed p C (l+1) b g →
    1 ≤ l → S.scan (l+1) b g d ≥ S.scan l b g d + 1
  pass : ∀ g d, List.length g=p+1 → List.length d=n →
    S.scan 1 true g d ≥ entry S g d + 1
  carry : ∀ g a d, List.length g=p+1 → List.length a+1+List.length d=n → d≠[] →
    S.inc g a (true::d) ≥ S.inc g (a++[false]) d + 1
  write : ∀ g a d, List.length g=p+1 → List.length a+1+List.length d=n →
    S.inc g a (false::d) ≥ S.turn g (a++true::d) + 1
  toggle : ∀ g d, List.length g=p+1 → List.length d=n →
    S.turn g d ≥ S.scan (p+1) (par (flip g)) (flip g) d + 1

variable {p n C : Nat} {S : Score R} {B h : R}

theorem scanCost (V : Valid p n C B S) (g d : Bits) (l : Nat) (b : Bool)
    (hg : g.length=p+1) (hd : d.length=n) (ok : allowed p C l b g) :
    S.scan l b g d ≥ (if b then entry S g d + 1 else 0) + (l:R)-1 := by
  induction l with
  | zero => unfold allowed at ok; omega
  | succ l ih =>
    cases l with
    | zero =>
      have a := V.pass g d hg hd
      have q := (V.scanRange g d 1 b hg hd ok).1
      cases b <;> simp <;> grind
    | succ l =>
      have q := V.read g d _ b hg hd ok (by omega)
      specialize ih (by have := V.variant; unfold allowed at *; omega)
      grind

theorem carries (V : Valid p n C B S) (g a d : Bits) (t : Nat)
    (hg : g.length=p+1) (hd : a.length+t+d.length=n) (ne : d≠[]) :
    S.inc g a (fill true t d) ≥ S.inc g (a ++ fill false t []) d + (t:R) := by
  induction t generalizing a with
  | zero => simp [fill, Semiring.natCast_zero, Semiring.add_zero]
  | succ t ih =>
    have x := V.carry g a (fill true t d) hg (by simp [fill]; omega)
      (by intro e; simp [fill] at e; grind)
    specialize ih (a++[false]) (by simp; omega)
    simp only [fill, List.replicate_succ, List.cons_append, List.append_assoc,
      List.append_nil] at *
    grind

theorem increment (V : Valid p n C B S) (g u : Bits) (t : Nat)
    (hg : g.length=p+1) (hd : t+1+u.length=n) :
    entry S g (fill true t (false::u)) ≥
      S.turn g (fill false t (true::u)) + 1 + (t:R) := by
  have a := carries V g [] (false::u) t hg (by simp; omega) (by simp)
  have b := V.write g (fill false t []) u hg (by simp [fill,hd])
  simp only [entry,fill,List.nil_append,List.append_nil] at *
  grind

theorem turnCost (V : Valid p n C B S) (b : Bool) (s d : Bits)
    (hs : s.length=p) (hd : d.length=n) :
    S.turn (guard b s) d ≥ (if !b then entry S (guard (!b) s) d + 1 else 0) + (p:R)+1 := by
  have hg (v : Bool) : (guard v s).length=p+1 := by simp [guard,hs]
  have a := V.toggle _ _ (hg b) hd
  rw [guardFlip,guardPar] at a
  have c := scanCost V _ _ (p+1) (!b) (hg (!b)) hd (by simp [allowed,guardPar])
  grind

theorem paths (V : Valid p n C B S) : Paths p n C B (entry S) := by
  have hg (s : Bits) (hs : s.length=p) (b : Bool) : (guard b s).length=p+1 := by simp [guard,hs]
  have hn := V.count
  have hc := V.variant
  constructor
  · intro s hs
    have hd : (fill false n).length=n := by simp [fill]
    have a := (V.turnRange _ _ (hg s hs false) hd).2
    have b := turnCost V false s _ hs hd
    simp at b; grind
  · intro s hs
    have a := carries V _ [] [true] (n-1) (hg s hs true) (by simp; omega) (by simp)
    have z := (V.incRange _ (fill false (n-1) []) [true] (hg s hs true)
      (by simp [fill]; omega) (by simp)).1
    have e : fill true n = fill true (n-1) [true] := by
      rw [← fillLast, Nat.sub_add_cancel hn]
    rw [e]
    simp only [List.nil_append] at a
    have j : ((n-1:Nat):R)+1 = (n:R) := by
      rw [← Semiring.natCast_succ, Nat.sub_add_cancel hn]
    unfold entry; grind
  · intro s d hs hd
    have ok : allowed p C C true (guard false s) := by unfold allowed; omega
    have a := (V.scanRange _ _ _ _ (hg s hs false) hd ok).2
    have b := scanCost V _ _ _ _ (hg s hs false) hd ok
    simp at b; grind
  · intro t u s hu hs
    have a := increment V _ u t (hg s hs false) hu
    have b := turnCost V false s (fill false t (true::u)) hs (by simp [fill]; omega)
    simp at b; grind
  · intro s hs
    have a := increment V _ [] (n-1) (hg s hs true) (by simp; omega)
    have b := turnCost V true s (fill false (n-1) [true]) hs (by simp [fill]; omega)
    have j : ((n-1:Nat):R)+1 = (n:R) := by
      rw [← Semiring.natCast_succ, Nat.sub_add_cancel hn]
    simp at b; grind

end Parity

/- Witness -/
open Lean Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
namespace Parity
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

-- Sum of unary bit tables. The index starts at i.
def wt (x : R) (i : Nat) := x*2^i-1
def W (x : R) (i : Nat) : Bits → R
  | [] => 0
  | b::s => (if b then wt x i else 0) + W x (i+1) s

theorem splitW (x : R) (i : Nat) (a d : Bits) :
    W x i (a++d) = W x i a + W x (i+a.length) d := by
  induction a generalizing i with
  | nil => simp [W]; grind
  | cons b a ih =>
    simp only [List.cons_append,List.length_cons,W,ih]
    rw [show i+1+a.length=i+(a.length+1) by omega]
    grind

theorem bitChange (x : R) (a d : Bits) :
    W x 0 (a++true::d) = W x 0 (a++false::d) + wt x a.length := by
  rw [splitW,splitW]; simp [W]; grind

theorem grows (x : R) (hx : 1 ≤ x) (i : Nat) : 1 ≤ x*2^i := by
  induction i with
  | zero => grind
  | succ i ih => rw [Semiring.pow_succ]; grind

theorem bounds (x : R) (hx : 1 ≤ x) (i : Nat) (d : Bits) :
    0 ≤ W x i d ∧ W x i d ≤ x*2^(i+d.length)-x*2^i-(d.length:R) := by
  induction d generalizing i with
  | nil => simp [W]; grind
  | cons b d ih =>
    specialize ih (i+1)
    have a := grows x hx i
    rw [show i+1+d.length=i+(d.length+1) by omega,Semiring.pow_succ] at ih
    cases b <;> simp only [List.length_cons,W,wt] <;> grind

def low (p n : Nat) : Score R :=
  let x : R := p+4
  let B := x*2^n-3
  { turn := fun _ d => B-W x 0 d
    scan := fun l _ _ d => B-1-((p:R)+1-l)-W x 0 d
    inc := fun _ a d => B+1-wt x a.length-W x a.length d }

theorem lowValid {p n C : Nat} (hn : 1 ≤ n) (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Valid p n C (((p:R)+4)*2^n-3) (low p n) := by
  let x : R := p+4
  have hx : 1 ≤ x := by unfold x; grind
  have total (d : Bits) (hd : d.length=n) := bounds x hx 0 d
  constructor
  · exact hn
  · exact hc
  · intro g d l b hg hd ok
    have a := total d hd
    rw [hd,Nat.zero_add] at a
    have l1 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.1
    have l2 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.2.1
    simp only [low]; unfold x at a; grind
  · intro g a d hg hd ne
    have z := bounds x hx a.length d
    rw [hd] at z
    have q : 2 ≤ x*2^a.length := by
      clear z hd ne hg
      induction a with
      | nil => simp; unfold x; grind
      | cons b a ih => rw [List.length_cons, Semiring.pow_succ]; grind
    have dl := OrderedRing.natCast_le_natCast_of_le (R:=R) 1 d.length (by cases d <;> simp_all)
    simp only [low,wt]; unfold x at z q; grind
  · intro g d hg hd
    have a := total d hd
    rw [hd,Nat.zero_add] at a
    simp only [low]; unfold x at a; grind
  · intros; simp only [low]; grind
  · intros; simp only [entry,low,wt,List.length_nil]; grind
  · intros; simp only [low,W,wt,List.length_append,List.length_singleton,Semiring.pow_succ]; grind
  · intro g a d hg hd
    have q := (bounds x hx 0 a).1
    simp only [low,splitW,Nat.zero_add,W]; unfold x at q; grind
  · intros; simp only [low]; grind

-- For n=r+2 take x=2^(-r). The top bit has weight 1,
-- all others have nonpositive weight.
theorem prefixBound {x : R} (hx : 0 ≤ x) (i j : Nat) (hij : i ≤ j) :
    x*2^i ≤ x*2^j := by
  induction j with
  | zero => rw [show i=0 by omega]; grind
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; grind
    specialize ih (by omega)
    have aux : 0 ≤ x*2^j := by
      apply OrderedRing.mul_nonneg hx
      clear ih e hij
      induction j with
      | zero => grind
      | succ j u => rw [Semiring.pow_succ]; grind
    rw [Semiring.pow_succ]; grind

theorem smallW (x : R) (hx : 0 ≤ x) (i : Nat) (d : Bits) (e : x*2^(i+d.length) ≤ 2) :
    x*2^(i+d.length)-x*2^i-(d.length:R) ≤ W x i d ∧ W x i d ≤ 0 := by
  induction d generalizing i with
  | nil => simp [W]; grind
  | cons b d ih =>
    rw [List.length_cons,← Nat.add_assoc,Semiring.pow_succ] at e
    have z : x*2^(i+1+d.length) ≤ 2 := by
      rw [show i+1+d.length=i+d.length+1 by omega,Semiring.pow_succ]; exact e
    have aux := prefixBound hx i (i+d.length) (by omega)
    specialize ih (i+1) z
    rw [show i+1+d.length=i+d.length+1 by omega,Semiring.pow_succ,Semiring.pow_succ] at ih
    cases b <;> simp only [W,wt,List.length_cons,← Nat.add_assoc,Semiring.pow_succ] <;> grind

def pot (x : R) (d : Bits) := 2-x-W x 0 d

theorem potRange {r : Nat} {x : R} (hx : 0 ≤ x) (ex : x*2^r=1)
    (d : Bits) (hd : d.length=r+2) :
    1-x ≤ pot x d ∧ pot x d ≤ (r:R)+1 := by
  rw [← List.reverse_reverse d] at hd ⊢
  generalize d.reverse = u at *
  cases u with
  | nil => simp at hd
  | cons b a =>
    rw [List.reverse_cons] at hd ⊢
    generalize a.reverse = d at hd ⊢
    have n : d.length=r+1 := by simp at hd; omega
    have e : x*2^(0+d.length)=2 := by rw [Nat.zero_add,n,Semiring.pow_succ]; grind
    have w := smallW x hx 0 d (by grind)
    rw [e,n] at w
    unfold pot
    rw [splitW]
    cases b <;> simp only [W,wt,e] <;> grind

def bonus (p : Nat) (x : R) (g : Bits) : R :=
  if par g then 0 else (p:R)+4-x

def middle (p : Nat) (x : R) : Score R :=
  { turn := fun g d => (p:R)+pot x d+x+bonus p x g
    scan := fun l b g d => (l:R)+pot x d+
      (if b then (p:R)+2+bonus p x g else x-2)
    inc := fun g a d => (p:R)+2+pot x (a++d)-(x*2^a.length-x)+bonus p x g }

theorem flipPar (g : Bits) (hg : g≠[]) : par (flip g) = !(par g) := by
  cases g with
  | nil => contradiction
  | cons b g => simp [flip,par]

theorem middleValid {r p C : Nat} {x : R} (hx : 0 ≤ x) (ex : x*2^r=1)
    (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Valid p (r+2) C ((C:R)+2*p+r+6+(1-x)) (middle p x) := by
  have one := prefixBound hx 0 r (by omega)
  have xp : x ≤ 1 := by grind
  have cp := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hc.2.1
  have c1 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hc.1
  constructor
  · omega
  · exact hc
  · intro g d l b hg hd ok
    have u := potRange hx ex d hd
    have l1 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.1
    have l2 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.2.1
    have lc : l ≤ C ∨ b = par g := ok.2.2
    by_cases h : l ≤ C
    · have l3 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ h
      simp only [middle,bonus]; split <;> grind
    · have t : b=par g := by grind
      rw [t]; simp only [middle,bonus]; split <;> grind
  · intro g a d hg hd ne
    have u := potRange hx ex (a++d) (by simpa using hd)
    have lo := prefixBound hx 0 a.length (by omega)
    have hi := prefixBound hx a.length (r+1) (by
      have : 1 ≤ d.length := by cases d <;> simp_all
      omega)
    rw [Semiring.pow_succ] at hi
    simp only [middle,bonus]; split <;> grind
  · intro g d hg hd
    have u := potRange hx ex d hd
    simp only [middle,bonus]; split <;> grind
  · intros; simp only [middle]; grind
  · intros; simp only [middle,entry,List.nil_append,List.length_nil]; grind
  · intro g a d hg hd ne
    have e := bitChange x a d
    simp only [middle,pot,List.append_assoc,List.singleton_append,List.length_append,
      List.length_singleton,Semiring.pow_succ]
    unfold wt at e; grind
  · intro g a d hg hd
    have e := bitChange x a d
    simp only [middle,pot]; unfold wt at e; grind
  · intro g d hg hd
    have ne : g≠[] := by intro e; simp [e] at hg
    simp only [middle,bonus,flipPar g ne]
    cases par g <;> simp <;> grind

theorem localLow (p n : Nat) : Local p false (entry (low p n : Score R)) := by
  apply Local.miss 0 (by omega)
  intro d s; rfl

theorem localMiddle (p : Nat) (x : R) : Local p true (entry (middle p x)) := by
  let f : Table R := fun _ d => (p:R)+2+pot x ([]++d)-(x*2^(([] : Bits).length : Nat)-x)
  exact Local.add (f:=f) (Local.miss 0 (by omega) (by intro d s; rfl))
    (Local.whole (bonus p x) rfl)
end Parity

/- Exact -/
open Lean Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
namespace Parity

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {p C r : Nat} {B : R} {S : Score R}

-- A concrete maximal path, g even, counter 011...11 (MSB first).
-- The first scan may start one control later on the omitted variant.
theorem actualLower (V : Valid p (r+2) C B S) :
    B ≥ (C:R)+2*p+r+6 := by
  let s := List.replicate p false
  have hs : s.length=p := by simp [s]
  have hg (b : Bool) : (guard b s).length=p+1 := by simp [guard,hs]
  have a := (paths V).before s (fill true (r+1) [false]) hs (by simp [fill])
  have b := (paths V).cycle (r+1) [] s rfl hs
  have c := increment V _ (fill false r [true]) 0 (hg true) (by simp [fill]; omega)
  have d := turnCost V true s (true::fill false r [true]) hs (by simp [fill])
  simp only [fill,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
    Bool.not_true,Bool.false_eq_true,ite_false] at *
  grind

theorem oneLower (V : Valid p 1 C B S) : B ≥ 2*(p:R)+4 := by
  let s := List.replicate p false
  have hs : s.length=p := by simp [s]
  have a := (paths V).start s hs
  have b := (paths V).finish s hs
  change entry S (guard true s) (fill false 1) ≥ _ at b
  grind

def one (p : Nat) : Score R :=
  let z : Bits → R := fun d => if d.headD false then 0 else (p:R)+2
  let e : Bits → R := fun g => if par g then 0 else 1
  { turn := fun g d => (p:R)+1+z d+e g
    scan := fun l b g d => (l:R)+z d+(if b then e g else -1)
    inc := fun g _ d => z d+e g }

theorem oneValid (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Valid p 1 C (2*(p:R)+4) (one p) := by
  constructor
  · omega
  · exact hc
  · intro g d l b hg hd ok
    have a := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.1
    have b' := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.2.1
    simp only [one]; grind
  · intros; simp only [one]; grind
  · intros; simp only [one]; grind
  · intros; simp only [one]; grind
  · intros; simp only [one,entry]; grind
  · intro g a d hg hd ne
    have : d.length=0 := by omega
    simp_all
  · intro g a d hg hd
    have : a=[] := List.length_eq_zero_iff.mp (by omega)
    simp [one,this]; grind
  · intro g d hg hd
    have ne : g≠[] := by intro e; simp [e] at hg
    simp only [one,flipPar g ne]
    cases par g <;> simp <;> grind

-- Number of ones, and number of ones excluding the most significant bit.
def pop : Bits → Nat
  | [] => 0
  | b::d => b.toNat + pop d

def u (d : Bits) := pop d.dropLast

theorem popAdd (a d : Bits) : pop (a++d) = pop a + pop d := by
  induction a <;> simp [pop] <;> grind

theorem popLe (a : Bits) : pop a ≤ a.length := by
  induction a with
  | nil => simp [pop]
  | cons b a ih => cases b <;> simp [pop] <;> omega

theorem uAppend (a d : Bits) (ne : d≠[]) :
    u (a++d) = pop a + u d := by
  simp [u,List.dropLast_append_of_ne_nil ne,popAdd]

def high (p : Nat) : Score R :=
  { turn := fun g d => (p:R)+1+(if par g then 0 else (p:R)+3+u d)
    scan := fun l b g d => (l:R) + (if b then
      (if par g then (p:R)+2+u d else 2*(p:R)+4+d.length) else -1)
    inc := fun g a d => if par g then (p:R)+2+u (a++d)
      else 2*(p:R)+4+d.length+pop a }

theorem highValid (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Valid p (r+2) C ((C:R)+2*p+r+6) (high p) := by
  have cp := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hc.2.1
  have up (d : Bits) (hd : d.length=r+2) : (u d:R) ≤ (r:R)+1 := by
    have a := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ (popLe d.dropLast)
    rw [List.length_dropLast,hd] at a
    unfold u; grind
  constructor
  · omega
  · exact hc
  · intro g d l b hg hd ok
    have a := up d hd
    have l1 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.1
    have l2 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ ok.2.1
    have lc : l ≤ C ∨ b = par g := ok.2.2
    by_cases h : l ≤ C
    · have l3 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ h
      simp only [high,hd]; grind
    · have t : b=par g := by grind
      rw [t]; simp only [high,hd]; grind
  · intro g a d hg hd ne
    have z := up (a++d) (by simpa using hd)
    have v := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ (popLe a)
    have j := congrArg (Nat.cast (R:=R)) hd
    simp only [high]; grind
  · intro g d hg hd
    have z := up d hd
    simp only [high]; grind
  · intros; simp only [high]; grind
  · intros; simp only [high,entry,List.nil_append,pop]; grind
  · intro g a d hg hd ne
    have e : u (true::d) = 1+u d := by
      simpa [pop] using uAppend [true] d ne
    simp only [high,uAppend a _ (List.cons_ne_nil _ _),uAppend _ d ne,popAdd,
      pop,e,List.length_cons]; simp; grind
  · intro g a d hg hd
    have e : u (a++true::d) ≤ pop a + d.length := by
      rw [uAppend a _ (by simp)]
      have z := popLe (true::d).dropLast
      simp at z
      exact Nat.add_le_add_left z _
    have j := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ e
    simp only [high,List.length_cons]; grind
  · intro g d hg hd
    have ne : g≠[] := by intro e; simp [e] at hg
    simp only [high,flipPar g ne]; cases par g <;> simp <;> grind

end Parity

/- Order -/
open Lean Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
namespace Parity
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {p n C r : Nat} {B h : R} {S : Score R}

def Agree (is : List Nat) (a b : Bits) := ∀ i ∈ is, a[i]? = b[i]?

-- Finite sums of arbitrary functions on listed original coordinates.
-- Values off the fixed-width domain have no effect.
inductive Order (p n r : Nat) : Table R → Prop
  | factor {f : Table R} (gs ds : List Nat) (size : gs.length+ds.length ≤ r)
      (dep : ∀ g d g' d' : Bits, g.length=p+1 → d.length=n →
        g'.length=p+1 → d'.length=n → Agree gs g g' → Agree ds d d' → f g d=f g' d') :
      Order p n r f
  | add {f g} : Order p n r f → Order p n r g → Order p n r (fun a d => f a d+g a d)

def Ranked (p n r : Nat) (S : Score R) :=
  Order p n r S.turn ∧
  (∀ i : Nat, i<n → Order p n r (fun g d => S.inc g (d.take i) (d.drop i))) ∧
  (∀ l (b : Bits → Bool), Order p n r (fun g d => S.scan l (b g) g d))

theorem Order.congr {f g : Table R} (hf : Order p n r f)
    (e : ∀ a d : Bits, a.length=p+1 → d.length=n → f a d=g a d) : Order p n r g := by
  induction hf generalizing g with
  | factor gs ds size dep =>
    apply Order.factor gs ds size
    intros a d a' d' ha hd ha' hd' x y
    rw [← e _ _ ha hd,← e _ _ ha' hd']
    exact dep _ _ _ _ ha hd ha' hd' x y
  | @add f t hf ht ih jh =>
    have u := ih (g:=fun a d => g a d - t a d) (by intros; grind)
    -- rewrite with a global function identity, independent of widths
    have z : g = fun a d => g a d - t a d + t a d := by funext a d; grind
    exact z.symm ▸ Order.add u ht

theorem missing {gs : List Nat} (i : Nat) (hi : i ∉ gs) (f : Bits → R)
    (hf : ∀ a b : Bits, a.length=b.length → Agree gs a b → f a=f b) :
    Blind i f := by
  induction i generalizing gs f with
  | zero =>
    intro s
    apply hf (false::s) (true::s) rfl
    intro j hj
    cases j with
    | zero => contradiction
    | succ => rfl
  | succ i ih =>
    intro b
    apply ih (gs:=gs.filterMap (fun j => match j with | 0 => none | l+1 => some l)) (by
      simp [List.mem_filterMap]
      intro j hj
      cases j <;> simp <;> grind)
    intro a c he ha
    apply hf _ _ (by simp [he])
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      exact ha j (List.mem_filterMap.mpr ⟨j+1,hj,rfl⟩)

theorem extend {top : Bool} {f : Table R} (H : Order p n r f)
    (limit : r ≤ p+top.toNat) :
    ∃ t : Table R, Local p top t ∧ ∀ g d : Bits, g.length=p+1 → d.length=n → f g d=t g d := by
  induction H with
  | @factor f gs ds size dep =>
    by_cases z : List.range (p+1) ⊆ gs
    · have v := List.Nodup.length_le_of_subset List.nodup_range z
      rw [List.length_range] at v
      have ht : top=true := by cases top <;> simp_all <;> omega
      have hd : ds=[] := by simp [ht] at limit; apply List.length_eq_zero_iff.mp; omega
      refine ⟨_,Local.whole (fun g => f g (fill false n)) ht,?_⟩
      intro g d hg h
      apply dep _ _ _ _ hg h hg (by simp [fill]) (by intro i hi; rfl)
      simp [Agree,hd]
    · unfold List.Subset at z
      have ex : ∃ i, i ∈ List.range (p+1) ∧ i ∉ gs := by apply Classical.byContradiction; intro h; apply z; intro i hi; apply Classical.byContradiction; intro hh; exact h ⟨i,hi,hh⟩
      obtain ⟨i,hi,miss⟩ := ex
      refine ⟨fun g d => if g.length=p+1 ∧ d.length=n then f g d else 0,
        Local.miss i (by have := List.mem_range.mp hi; omega) ?_,by intros; simp_all⟩
      intro d
      apply missing i miss
      intro a b he ha
      split
      · rename_i ok
        rw [ite_eq_left (by grind)]
        exact dep a d b d ok.1 ok.2 (by omega) ok.2 ha (by intro j hj; rfl)
      · rw [ite_eq_right (by grind)]
  | add _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨_,Local.add ha hb,by intro g d hg hd; dsimp; rw [ea g d hg hd,eb g d hg hd]⟩

theorem restrictEntry {top : Bool} (V : Valid p n C B S) (H : Order p n r (entry S))
    (limit : r ≤ p+top.toNat) : ∃ f : Table R, Local p top f ∧ Paths p n C B f := by
  obtain ⟨f,hf,e⟩ := extend H limit
  have P := paths V
  refine ⟨f,hf,?_⟩
  have u (s : Bits) (b : Bool) (hs : s.length=p) : (guard b s).length=p+1 := by simp [guard,hs]
  constructor
  · intro s hs; rw [← e _ _ (u s _ hs) (by simp [fill])]; exact P.start s hs
  · intro s hs; rw [← e _ _ (u s _ hs) (by simp [fill])]; exact P.endOdd s hs
  · intro s d hs hd; rw [← e _ _ (u s _ hs) hd]; exact P.before s d hs hd
  · intro t v s hv hs
    rw [← e _ _ (u s _ hs) (by simp [fill]; omega),← e _ _ (u s _ hs) (by simp [fill]; omega)]
    exact P.cycle t v s hv hs
  · intro s hs
    have := V.count
    rw [← e _ _ (u s _ hs) (by simp [fill]; omega)]
    exact P.finish s hs

theorem Order.sub {f g : Table R} (a : Order p n r f) (b : Order p n r g) :
    Order p n r (fun s d => f s d - g s d) := by
  have neg : Order p n r (fun s d => -g s d) := by
    clear a
    induction b with
    | factor gs ds size dep =>
      apply Order.factor gs ds size
      intro s d t e hs hd ht he i j
      exact congrArg Neg.neg (dep _ _ _ _ hs hd ht he i j)
    | add _ _ ih jh => exact (ih.add jh).congr (by intros; dsimp; grind)
  exact (a.add neg).congr (by intros; grind)

theorem fixed (c : R) : Order p n r (fun _ _ => c) :=
  .factor [] [] (by simp) (by intros; rfl)

theorem unary (hr : 1 ≤ r) (i : Nat) (f : Option Bool → R) :
    Order p n r (fun _ d => f d[i]?) := by
  apply Order.factor [] [i] hr
  intro g d g' d' _ _ _ _ _ a
  exact congrArg f (a i (by simp))

theorem sameGuard {s t : Bits} (hs : s.length=p+1) (ht : t.length=p+1)
    (a : Agree (List.range (p+1)) s t) : s=t := by
  apply List.ext_getElem (by omega)
  intro i hi hj
  have e := a i (List.mem_range.mpr (by omega))
  simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using e

theorem guards (hr : p+1 ≤ r) (f : Bits → R) : Order p n r (fun g _ => f g) := by
  apply Order.factor (List.range (p+1)) [] (by simp [hr])
  intro g d g' d' hg _ hg' _ a _
  exact congrArg f (sameGuard hg hg' a)

theorem weightOrder (hr : 1 ≤ r) (x : R) (i j : Nat) :
    Order p n r (fun _ d => W x i (d.drop j)) := by
  suffices aux : ∀ t, Order p n r (fun _ d => W x i ((d.drop j).take t)) from
    (aux n).congr (by intro g d hg hd; simp [List.take_of_length_le (by simp [hd] : (d.drop j).length ≤ n)])
  intro t
  induction t with
  | zero => simpa [W] using (fixed (p:=p) (n:=n) (r:=r) (0:R))
  | succ t ih =>
    have z := unary (p:=p) (n:=n) hr (j+t) (fun v => W x (i+t) v.toList)
    apply (ih.add z).congr
    intro g d hg hd
    rw [List.take_add_one,splitW,List.getElem?_drop]
    by_cases a : t ≤ (d.drop j).length
    · rw [List.length_take_of_le a]
    · rw [List.getElem?_eq_none (by simp at a; omega : d.length ≤ j+t)]
      rfl

theorem weight0 (hr : 1 ≤ r) (x : R) :
    Order p n r (fun _ d => W x 0 d) := by
  simpa using (weightOrder (p:=p) (n:=n) hr x 0 0)

theorem lowOrder (hr : 1 ≤ r) : Ranked p n r (low p n : Score R) := by
  unfold Ranked
  constructor
  · exact (fixed _).sub (weight0 hr _)
  constructor
  · intro i hi
    apply ((fixed (p:=p) (n:=n) (((p:R)+4)*2^n-3+1-wt ((p:R)+4) i)).sub
      (weightOrder hr ((p:R)+4) i i)).congr
    intro g d hg hd
    simp [low,List.length_take_of_le (by omega : i ≤ d.length)]
  · intro l b; exact (fixed _).sub (weight0 hr _)

theorem midOrder (x : R) : Ranked p n (p+1) (middle p x) := by
  have a : Order p n (p+1) (fun _ d => pot x d) :=
    (fixed (2-x)).sub (weight0 (by omega) x)
  have b := guards (n:=n) (p:=p) (r:=p+1) (by omega) (bonus p x)
  constructor
  · exact (((fixed (p:R)).add a).add (fixed x)).add b
  constructor
  · intro i hi
    apply ((((fixed ((p:R)+2)).add a).sub (fixed (x*2^i-x))).add b).congr
    intro g d hg hd
    simp [middle,List.length_take_of_le (by omega : i ≤ d.length)]
  · intro l ok
    exact ((fixed (l:R)).add a).add (guards (by omega) (fun g =>
      if ok g then (p:R)+2+bonus p x g else x-2))

theorem oneOrder (hr : p+1 ≤ r) : Ranked p 1 r (one p : Score R) := by
  let z := fun d : Bits => if d.headD false then (0:R) else (p:R)+2
  have a : Order p 1 r (fun _ d => z d) := by
    apply (unary (p:=p) (n:=1) (r:=r) (by omega) 0
      (fun v => if v.getD false then (0:R) else (p:R)+2)).congr
    intro g d _ _; cases d <;> rfl
  have e := guards (p:=p) (n:=1) (r:=r) (by omega) (fun g => if par g then (0:R) else 1)
  constructor
  · exact ((fixed ((p:R)+1)).add a).add e
  constructor
  · intro i hi
    rw [show i=0 by omega]
    exact a.add e
  · intro l b
    exact ((fixed (l:R)).add a).add (guards (by omega) (fun g =>
      if b g then (if par g then (0:R) else 1) else -1))

theorem mask {f : Table R} (hf : Order p n 1 f) (b : Bits → Bool) (hr : p+2 ≤ r) :
    Order p n r (fun g d => if b g then f g d else 0) := by
  induction hf with
  | factor gs ds size dep =>
    apply Order.factor (List.range (p+1)) ds (by simp; omega)
    intro g d g' d' hg hd hg' hd' a c
    have e := sameGuard hg hg' a
    subst g'
    have w := dep g d g d' hg hd hg hd' (by intro i hi; rfl) c
    simp [w]
  | add _ _ ih jh =>
    apply (ih.add jh).congr
    intro g d hg hd; cases b g <;> simp <;> grind

theorem countOrder (i : Nat) : Order p n 1 (fun _ d => (pop (d.take i):R)) := by
  induction i with
  | zero => simpa [pop,Semiring.natCast_zero] using (fixed (p:=p) (n:=n) (r:=1) (0:R))
  | succ i ih =>
    apply (ih.add (unary (by omega) i (fun v => (pop v.toList:R)))).congr
    intro g d hg hd
    rw [List.take_add_one,popAdd,Semiring.natCast_add]

theorem highOrder (hr : p+2 ≤ r) : Ranked p n r (high p : Score R) := by
  have a : Order p n 1 (fun _ d => (u d:R)) := by
    apply (countOrder (n-1)).congr
    intro g d hg hd; simp [u,List.dropLast_eq_take,hd]
  constructor
  · apply ((fixed ((p:R)+1)).add (mask ((fixed ((p:R)+3)).add a) (fun g => !par g) hr)).congr
    intro g d hg hd; cases h : par g <;> simp [high,h]
  constructor
  · intro i hi
    have m := mask ((fixed ((p:R)+2)).add a) par hr
    have z := mask ((fixed (p:=p) (n:=n) (2*(p:R)+4+((n-i:Nat):R))).add
      (countOrder i)) (fun g => !par g) hr
    apply (m.add z).congr
    intro g d hg hd
    cases h : par g <;> simp [high,h,hd] <;> grind
  · intro l b
    have m := mask ((fixed ((p:R)+2)).add a) (fun g => b g && par g) hr
    have v := guards (p:=p) (n:=n) (r:=r) (by omega) (fun g =>
      if b g then (if par g then (0:R) else 2*(p:R)+4+n) else -1)
    apply (((fixed (l:R)).add v).add m).congr
    intro g d hg hd
    cases h : par g <;> cases t : b g <;> simp [high,h,hd] <;> grind
end Parity

/- Hierarchy -/
open Lean Grind Std
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
namespace Parity
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {p C n r j : Nat} {h : R}

-- Attainment even with arbitrary guard-dependent scan reindexing.
-- Necessity even with the degree restriction only at I₀.
def Optimum (p n C j : Nat) (value : R) : Prop :=
  (∃ S : Score R, Valid p n C value S ∧ Ranked p n j S) ∧
  (∀ (S : Score R) (B : R), Valid p n C B S → Order p n j (entry S) → value ≤ B)

theorem lowOptimum (hh : h+h=1) (hp : 0 ≤ h) (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1)
    (hn : 1 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ p) :
    Optimum p n C j (((p:R)+4)*2^n-3) := by
  refine ⟨⟨_,lowValid hn hc,lowOrder hj⟩,?_⟩
  intro S B V H
  obtain ⟨f,a,t⟩ := restrictEntry (top:=false) V H hj'
  exact below t a hh hp

theorem dyadic (hh : h+h=1) (hp : 0 ≤ h) (r : Nat) :
    0 ≤ h^r ∧ h^r*2^r=1 := by
  induction r with
  | zero => grind
  | succ r ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    refine ⟨OrderedRing.mul_nonneg ih.1 hp,?_⟩
    have e := congrArg (fun z => (h^r * (2:R)^r)*z) hh
    grind

theorem thresholdOptimum (hh : h+h=1) (hp : 0 ≤ h) (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Optimum p (r+2) C (p+1) ((C:R)+2*p+r+6+(1-h^r)) := by
  obtain ⟨hx,ex⟩ := dyadic hh hp r
  refine ⟨⟨_,middleValid hx ex hc,midOrder _⟩,?_⟩
  intro S B V H
  obtain ⟨f,a,t⟩ := restrictEntry (top:=true) V H (by simp)
  have q := threshold t a hh hp
  have z := OrderedRing.mul_le_mul_of_nonneg_left q hx
  have e := congrArg (fun u => u * (B-((C:R)+2*p+r+6))) ex
  grind

theorem highOptimum (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) (hj : p+2 ≤ j) :
    Optimum p (r+2) C j ((C:R)+2*p+r+6) :=
  ⟨⟨_,highValid hc,highOrder hj⟩, fun _ _ V _ => actualLower V⟩

theorem oneOptimum (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) (hj : p+1 ≤ j) :
    Optimum p 1 C j (2*(p:R)+4) :=
  ⟨⟨_,oneValid hc,oneOrder hj⟩, fun _ _ V _ => oneLower V⟩

end Parity

/- Runs -/
namespace Parity
inductive State where
  | scan (l : Nat) (ok : Bool) (g d : Bits)
  | inc (g a d : Bits)
  | turn (g d : Bits)
open State

-- An execution prefix. No edge for a failed final read or top carry.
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

variable {p n C t : Nat} {B : Int} {S : Score Int} {s : State}

def legal (p n C : Nat) : State → Prop
  | scan l b g d => g.length=p+1 ∧ d.length=n ∧ allowed p C l b g
  | inc g a d => g.length=p+1 ∧ a.length+d.length=n ∧ d≠[]
  | turn g d => g.length=p+1 ∧ d.length=n

def value (S : Score Int) : State → Int
  | scan l b g d => S.scan l b g d
  | inc g a d => S.inc g a d
  | turn g d => S.turn g d

theorem range (V : Valid p n C B S) (ok : legal p n C s) :
    0 ≤ value S s ∧ value S s ≤ B := by
  cases s with
  | scan => exact V.scanRange _ _ _ _ ok.1 ok.2.1 ok.2.2
  | inc => exact V.incRange _ _ _ ok.1 ok.2.1 ok.2.2
  | turn => exact V.turnRange _ _ ok.1 ok.2

theorem cost (V : Valid p n C B S) (run : Run p n C s t) (ok : legal p n C s) :
    (t:Int) ≤ value S s := by
  have hc := V.variant
  have hn := V.count
  induction run with
  | stop => exact (range V ok).1
  | read hg hd allowed' hl _ ih =>
    have a := V.read _ _ _ _ hg hd allowed' hl
    specialize ih ⟨hg,hd,by unfold allowed at *; omega⟩
    simp only [value] at *; omega
  | pass hg hd _ ih =>
    have a := V.pass _ _ hg hd
    specialize ih ⟨hg,by simp [hd],by intro e; simp [e] at hd; omega⟩
    simp only [entry,value] at *; omega
  | carry hg hd ne _ ih =>
    have a := V.carry _ _ _ hg hd ne
    specialize ih ⟨hg,by simpa using hd,ne⟩
    simp only [value] at *; omega
  | write hg hd _ ih =>
    have a := V.write _ _ _ hg hd
    specialize ih ⟨hg,by simp; omega⟩
    simp only [value] at *; omega
  | @toggle g d _ hg hd _ ih =>
    have a := V.toggle _ _ hg hd
    specialize ih ⟨by cases g <;> simp_all [flip],hd,by simp [allowed]⟩
    simp only [value] at *; omega

theorem peak (A : Nat → Prop) (base : A 0) (m : Nat) :
    ∃ k, A k ∧ k ≤ m ∧ ∀ i, A i → i ≤ m → i ≤ k := by
  induction m with
  | zero => exact ⟨0,base,by omega,by intros; omega⟩
  | succ m ih =>
    by_cases e : A (m+1)
    · exact ⟨_,e,by omega,by intros; omega⟩
    obtain ⟨k,hk,le,b⟩ := ih
    refine ⟨k,hk,by omega,?_⟩
    intro i hi h
    exact b i hi (by have : i≠m+1 := by intro z; exact e (z ▸ hi)
                     omega)

def Longest (p n C T : Nat) :=
  (∀ s t, legal p n C s → Run p n C s t → t ≤ T) ∧
  ∃ s, legal p n C s ∧ Run p n C s T

theorem longestOfOptimal {T : Nat} (V : Valid p n C (T:Int) S)
    (lb : ∀ (A : Score Int) (b : Int), Valid p n C b A → (T:Int) ≤ b) :
    Longest p n C T := by
  have ub (s t) (ok : legal p n C s) (run : Run p n C s t) : t ≤ T := by
    have := cost V run ok
    have := (range V ok).2
    omega
  refine ⟨ub,?_⟩
  apply Classical.byContradiction
  intro no
  have aux (s : State) := peak (Run p n C s) (.stop s) T
  let H (s : State) := Classical.choose (aux s)
  have spec (s : State) : Run p n C s (H s) ∧ H s ≤ T ∧
      ∀ i, Run p n C s i → i ≤ T → i ≤ H s := Classical.choose_spec (aux s)
  let A : Score Int := ⟨fun l b g d => H (scan l b g d),fun g a d => H (inc g a d),
    fun g d => H (turn g d)⟩
  have rng (s) (ok : legal p n C s) : 0 ≤ (H s:Int) ∧ (H s:Int) ≤ (T:Int)-1 := by
    have ne : H s ≠ T := fun e => no ⟨s,ok,e ▸ (spec s).1⟩
    have := (spec s).2.1
    omega
  have step (s v : State) (ok : legal p n C s)
      (mk : Run p n C v (H v) → Run p n C s (H v+1)) : (H s:Int) ≥ (H v:Int)+1 := by
    have run := mk (spec v).1
    have := (spec s).2.2 _ run (ub _ _ ok run)
    omega
  have hc := V.variant
  have v : Valid p n C ((T:Int)-1) A := by
    constructor
    · exact V.count
    · exact hc
    · intro g d l b hg hd ok; exact rng (scan l b g d) ⟨hg,hd,ok⟩
    · intro g a d hg hd ne; exact rng (inc g a d) ⟨hg,hd,ne⟩
    · intro g d hg hd; exact rng (turn g d) ⟨hg,hd⟩
    · intro g d l b hg hd ok hl
      exact step (scan (l+1) b g d) (scan l b g d) ⟨hg,hd,ok⟩ (.read hg hd ok hl)
    · intro g d hg hd
      exact step (scan 1 true g d) (inc g [] d) ⟨hg,hd,by unfold allowed; omega⟩ (.pass hg hd)
    · intro g a d hg hd ne
      exact step (inc g a (true::d)) (inc g (a++[false]) d)
        ⟨hg,by simp; omega,by simp⟩ (.carry hg hd ne)
    · intro g a d hg hd
      exact step (inc g a (false::d)) (turn g (a++true::d))
        ⟨hg,by simp; omega,by simp⟩ (.write hg hd)
    · intro g d hg hd
      exact step (turn g d) (scan (p+1) (par (flip g)) (flip g) d) ⟨hg,hd⟩ (.toggle hg hd)
  have := lb _ _ v
  omega

theorem longest {r : Nat} (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Longest p (r+2) C (C+2*p+r+6) := by
  apply longestOfOptimal (S:=high p)
  · simpa using (highValid (R:=Int) (r:=r) hc)
  · intro A b V; have := actualLower V; omega

theorem longestOne (hc : 1 ≤ C ∧ p ≤ C ∧ C ≤ p+1) :
    Longest p 1 C (2*p+4) := by
  apply longestOfOptimal (S:=one p)
  · simpa using (oneValid (R:=Int) hc)
  · intro A b V; have := oneLower V; omega

end Parity

/- Examples -/
open Parity
namespace Parity
private theorem changeValue {a b : Rat} {j : Nat}
    (H : Optimum 2 3 2 j a) (e : a=b) : Optimum 2 3 2 j b := e ▸ H

-- The omitted scanner, k=3, n=3. Only closed arithmetic uses decide.
theorem pair45 : Optimum 2 3 2 2 (45 : Rat) := by
  have t := lowOptimum (p:=2) (C:=2) (n:=3) (j:=2) (h:=(1/2:Rat))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact changeValue t (by decide +kernel)

theorem tripleHalf : Optimum 2 3 2 3 (27/2 : Rat) := by
  have t := thresholdOptimum (p:=2) (C:=2) (r:=1) (h:=(1/2:Rat))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact changeValue t (by decide +kernel)

theorem quadruple13 : Optimum 2 3 2 4 (13 : Rat) := by
  have t := highOptimum (R:=Rat) (p:=2) (C:=2) (r:=1) (j:=4) (by decide +kernel) (by decide +kernel)
  exact changeValue t (by decide +kernel)

theorem actual13 : Longest 2 3 2 13 := longest (r:=1) (by decide +kernel)
end Parity
