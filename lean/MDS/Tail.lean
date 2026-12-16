import MDS.Correlation
namespace MDS
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Total weight over all words with at least T defects, given j so far. -/
def tailWeight (a d : R) (T : Nat) : Nat → Nat → R
  | 0, j => if T ≤ j then 1 else 0
  | n+1, j => a * tailWeight a d T n j + d * tailWeight a d T n (j+1)

theorem twoMono {i j : Nat} (h : i ≤ j) : (2:R)^i ≤ (2:R)^j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this]; grind
  | succ n ih =>
    by_cases he : i = n+1
    · rw [he]; grind
    · have := ih (by omega)
      have := unitPow (show (1:R) ≤ 2 by grind) n
      rw [Semiring.pow_succ (2:R) n]
      grind

theorem tiltedBound {a d : R} (ha : 0 ≤ a) (hd : 0 ≤ d) (T n j : Nat) :
    (2:R)^T * tailWeight a d T n j ≤ (2:R)^j * (a + 2*d)^n := by
  induction n generalizing j with
  | zero =>
    rw [tailWeight, Semiring.pow_zero]
    split
    · rename_i hij
      have := twoMono (R:=R) hij
      grind
    · have := unitPow (show (1:R) ≤ 2 by grind) j
      grind
  | succ n ih =>
    have x := OrderedRing.mul_le_mul_of_nonneg_left (ih j) ha
    have y := OrderedRing.mul_le_mul_of_nonneg_left (ih (j+1)) hd
    rw [Semiring.pow_succ (2:R) j] at y
    rw [tailWeight, Semiring.pow_succ (a+2*d) n]
    grind

theorem truncation {ε : R} (he : 0 ≤ ε) (T V : Nat) :
    (2:R)^T * tailWeight (1+ε) ε T V 0 ≤ (1+3*ε)^V := by
  have h := tiltedBound (show 0 ≤ 1+ε by grind) he T V 0
  rw [Semiring.pow_zero, show 1+ε+2*ε = 1+3*ε by grind] at h
  grind
end MDS
