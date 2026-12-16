import MDS.Orbit
import MDS.Tail
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem natNonneg (n : Nat) : (0:R) ≤ (n:R) := by
  have h := castMono (R:=R) (Nat.zero_le n)
  rw [Semiring.natCast_zero] at h
  exact h

theorem cancel {a b c : R} (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) hc
  grind

theorem strict {a b c : R} (hc : 0 < c) (h : c*a < c*b) : a < b := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ a by grind) (show 0 ≤ c by grind)
  grind

theorem invpos {x : R} (h : 0 < x) : 0 < x⁻¹ := by
  have e := Field.mul_inv_cancel (show x ≠ 0 by grind)
  apply strict h
  grind

theorem bernoulli {z : R} (hz : 0 ≤ z) (k : Nat) :
    (1-(k:R)*z) * (1+z)^k ≤ 1 := by
  induction k with
  | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ k ih =>
    have a := natNonneg (R:=R) k
    have b := unitPow (show 1 ≤ 1+z by grind) k
    have c := OrderedRing.mul_le_mul_of_nonneg_left hz hz
    have d := OrderedRing.mul_le_mul_of_nonneg_left c (show 0 ≤ (k:R)+1 by grind)
    have e := OrderedRing.mul_le_mul_of_nonneg_left d (show 0 ≤ (1+z)^k by grind)
    rw [Semiring.natCast_succ, Semiring.pow_succ]
    grind

/-- Choose one precision before taking any tensor powers. s=ε⁻². -/
theorem precision (arch : Arch R) {lg : R → R} (g : LogLaw lg)
    {δ : R} (hd : 0 < δ) (full : R) :
    ∃ l ε s : R, 0 < ε ∧ 3*ε < 1 ∧ 0 < l ∧ l < 1 ∧ lg (1+3*ε) < l ∧
    l*full ≤ δ ∧ 1 ≤ s ∧ s*ε*ε = 1 := by
  obtain ⟨n,hn⟩ := arch δ (2*full) hd
  let k := n+3
  let x : R := (k:R)
  have hx : x = (n:R)+3 := by
    unfold x k
    rw [Semiring.natCast_succ, Semiring.natCast_succ, Semiring.natCast_succ]
    grind
  have nx := natNonneg (R:=R) n
  have hx' : 2 < x := by grind
  let ε := (6*x)⁻¹
  let l := 2*x⁻¹
  have ex : (6*x)*ε = 1 := Field.mul_inv_cancel (by grind)
  have ep : 0 < ε := invpos (by grind)
  have lp : 0 < l := by
    have := invpos (show 0 < x by grind)
    unfold l
    grind
  have lx : x*l = 2 := by
    have := Field.mul_inv_cancel (show x ≠ 0 by grind)
    unfold l
    grind
  have ep' : 3*ε < 1 := by
    have := OrderedRing.mul_lt_mul_of_pos_left hx' ep
    grind
  have unit : 1 ≤ 1+3*ε := by grind
  have pw := bernoulli (show 0 ≤ 3*ε by grind) k
  change (1-x*(3*ε)) * (1+3*ε)^k ≤ 1 at pw
  have z : 2*((1-x*(3*ε)) * (1+3*ε)^k) = (1+3*ε)^k := by
    have a : 2*(1-x*(3*ε)) = 1 := by grind
    rw [← Semiring.mul_assoc, a]; grind
  have b := unitPow unit k
  have hlog := g.mono (show 0 < (1+3*ε)^k by grind) (show (1+3*ε)^k ≤ 2 by grind)
  rw [logPow g unit, g.two] at hlog
  change x * lg (1+3*ε) ≤ 1 at hlog
  refine ⟨l,ε,(6*x)*(6*x),ep,ep',lp,strict (show 0 < x by grind) ?_,
    strict (show 0 < x by grind) ?_,cancel (show 0 < x by grind) ?_,?_,?_⟩
  · grind
  · grind
  · rw [← Semiring.mul_assoc, lx]
    have xe : x*δ = (n:R)*δ + 3*δ := by rw [hx]; grind
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ 6*x by grind)
      (show 0 ≤ 6*x by grind)
    grind
  · calc
      _ = ((6*x)*ε)*((6*x)*ε) := by grind
      _ = 1 := by rw [ex]; grind

/-- Exponential decay of the discarded norm. T is the first discarded
    defect count; a bounds the boundary norm in bits. -/
theorem smallTail {lg : R → R} (g : LogLaw lg)
    {ε l err : R} (he : 0 ≤ ε) {T a V m : Nat}
    (cut : l*(V:R) ≤ (T:R))
    (gap : (a:R) + (m:R) < (l-lg (1+3*ε))*(V:R))
    (bound : err ≤ (2:R)^a * tailWeight (1+ε) ε T V 0) :
    (2:R)^m * err ≤ 1 := by
  have unit : 1 ≤ 1+3*ε := by grind
  have two : (1:R) ≤ 2 := by grind
  have ha := unitPow two a
  have hm := unitPow two m
  have ht := unitPow two T
  have hv := unitPow unit V
  have hma := OrderedRing.mul_pos (show 0 < (2:R)^m by grind) (show 0 < (2:R)^a by grind)
  have hpow : ((2:R)^m * 2^a) * (1+3*ε)^V < 2^T := by
    apply Classical.byContradiction
    intro h
    have z := g.mono (show 0 < (2:R)^T by grind)
      (show 2^T ≤ ((2:R)^m * 2^a) * (1+3*ε)^V by grind)
    rw [g.mul hma (by grind), g.mul (by grind) (by grind), logPow g two,
        logPow g two, logPow g two, g.two, logPow g unit] at z
    grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:R)^m by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (truncation he T V)
    (show 0 ≤ (2:R)^m * 2^a by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:R)^T by grind)
  apply cancel (show 0 < (2:R)^T by grind)
  grind

/-- R = 2^k and t = R^3 are a cofinal choice in the original proof. -/
def side (k : Nat) : Nat := 2^k
def copies (k : Nat) : Nat := (side k)^3

theorem grow (k : Nat) : k+1 ≤ side k := by
  unfold side
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem large (arch : Arch R) {a : R} (ha : 0 < a) (b : R) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, b < a * (side k:R) := by
  obtain ⟨k₀,h⟩ := arch a b ha
  refine ⟨k₀,?_⟩
  intro k hk
  have hz := grow k
  have hh := castMono (R:=R) (show k₀ ≤ side k by omega)
  have := OrderedRing.mul_le_mul_of_nonneg_left hh (show 0 ≤ a by grind)
  grind

theorem tableBits {lg : R → R} (g : LogLaw lg) (k : Nat) :
    lg ((copies k:R)+1) ≤ 3*(side k:R) := by
  have hk := grow k
  have ht : (1:R) ≤ (copies k:R) := by
    have hs : 1 ≤ side k := by omega
    have h := castMono (R:=R) hs
    rw [Semiring.natCast_one] at h
    unfold copies
    rw [Semiring.natCast_pow]
    exact unitPow h 3
  have h := g.mono (show 0 < (copies k:R)+1 by grind)
    (show (copies k:R)+1 ≤ 2*(copies k:R) by grind)
  rw [g.mul (by grind) (by grind),g.two] at h
  have eq : (copies k:R) = ((2:R)^k)^3 := by
    unfold copies side
    rw [Semiring.natCast_pow, Semiring.natCast_pow]
    have z : ((2:Nat):R) = 2 := by
      rw [Semiring.natCast_succ, Semiring.natCast_one]; grind
    rw [z]
  have two : (1:R) ≤ 2 := by grind
  have three : ((3:Nat):R) = 3 := by
    rw [Semiring.natCast_succ, Semiring.natCast_succ, Semiring.natCast_one]; grind
  have el : lg (copies k:R) = 3*((k:R)*1) := by
    rw [eq, logPow g (unitPow two k), logPow g two, g.two, three]
  have hk' := castMono (R:=R) hk
  rw [Semiring.natCast_succ] at hk'
  grind

end MDS.BoxLimit
