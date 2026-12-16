import MDS.Geometry
import MDS.Precision
import MDS.Stage
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open MDS.Geometry MDS.Signs

variable {A B P : Type}

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem swapSum (xs : List A) (ys : List B) (f : A → B → R) :
    (xs.map fun i => (ys.map fun j => f i j).sum).sum =
      (ys.map fun j => (xs.map fun i => f i j).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sumConst]
    grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sumPair, ih]

theorem chooseAvg (xs : List A) (ne : xs ≠ []) (f : A → R) (z : R)
    (h : (xs.map f).sum ≤ (xs.length:R)*z) : ∃ x ∈ xs, f x ≤ z := by
  have hh : (xs.map fun x => f x + (-z)).sum ≤ 0 := by
    rw [sumPair,sumConst]; grind
  obtain ⟨x,hx,hf⟩ := someNonpos xs _ ne hh
  exact ⟨x,hx,by grind⟩

theorem chooseSign (n : Nat) (f : List Bool → R) (z : R)
    (h : cube n f ≤ (2:R)^n * z) : ∃ s : List Bool, s.length = n ∧ f s ≤ z := by
  induction n generalizing f with
  | zero =>
    rw [cube, Semiring.pow_zero] at h
    exact ⟨[],rfl,by grind⟩
  | succ n ih =>
    rw [cube, Semiring.pow_succ] at h
    by_cases hh : cube n (fun s => f (false::s)) ≤ (2:R)^n*z
    · obtain ⟨s,hs,hf⟩ := ih _ hh
      exact ⟨false::s,by simp [hs],hf⟩
    · obtain ⟨s,hs,hf⟩ := ih (fun s => f (true::s)) (by grind)
      exact ⟨true::s,by simp [hs],hf⟩

/-- Rows i encode external words and the real/imaginary coordinate.
    x is the full internal word. For fixed x, p ↦ shift p x enumerates
    the possible words on the other side exactly once. -/
structure Wiring (R A B P : Type) where
  xs : List A
  rows : List B
  choices : List P
  nonempty : choices ≠ []
  distinct : xs.Nodup
  n : Nat
  mask : A → List Bool
  len : ∀ x, (mask x).length = n
  inj : ∀ x y, mask x = mask y → x = y
  shift : P → A → A
  perm : ∀ x, (choices.map fun p => shift p x).Perm xs
  check : B → A → R
  residual : B → A → R

namespace Wiring
variable (W : Wiring R A B P)

def coeff (p : P) (i : B) (x : A) := W.check i x * W.residual i (W.shift p x)

def diag (p : P) : R :=
  (W.rows.map fun i => (W.xs.map fun x => W.coeff p i x * W.coeff p i x).sum).sum

def normSq (p : P) (s : List Bool) : R :=
  (W.rows.map fun i => amp W.xs W.mask (W.coeff p i) s * amp W.xs W.mask (W.coeff p i) s).sum

def total : R :=
  (W.rows.map fun i =>
    (W.xs.map fun x => W.check i x * W.check i x).sum *
    (W.xs.map fun y => W.residual i y * W.residual i y).sum).sum

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem signed (p : P) : cube W.n (W.normSq p) = (2:R)^W.n * W.diag p := by
  unfold normSq diag
  rw [cube_sum, MDS.Signs.mul_sum]
  congr 1
  apply List.map_congr_left
  intro i _
  exact secondMoment W.n W.xs W.distinct W.mask W.len W.inj _ _

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem shuffle (i : B) (x : A) :
    (W.choices.map fun p => W.coeff p i x * W.coeff p i x).sum =
    W.check i x * W.check i x * (W.xs.map fun y => W.residual i y * W.residual i y).sum := by
  rw [← permSum ((W.perm x).map (fun y => W.residual i y * W.residual i y))]
  rw [List.map_map, MDS.Signs.mul_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [coeff,Function.comp_def]
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem second : (W.choices.map W.diag).sum = W.total := by
  unfold diag total
  rw [swapSum]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [swapSum]
  simp only [shuffle]
  have right (a b : R) : a*b = b*a := by grind
  rw [right _ ((W.xs.map fun y => W.residual i y * W.residual i y).sum), MDS.Signs.mul_sum]
  congr 1
  apply List.map_congr_left
  intro x _
  grind

/-- One common choice works for the full sum of squared errors. -/
theorem select {z : R} (bound : W.total ≤ (W.choices.length:R)*z) :
    ∃ p ∈ W.choices, ∃ s : List Bool, s.length = W.n ∧ W.normSq p s ≤ z := by
  rw [← W.second] at bound
  obtain ⟨p,hp,hd⟩ := chooseAvg W.choices W.nonempty W.diag z bound
  refine ⟨p,hp,chooseSign W.n _ z ?_⟩
  rw [W.signed]
  exact OrderedRing.mul_le_mul_of_nonneg_left hd
    (by have := unitPow (show (1:R) ≤ 2 by grind) W.n; grind)

end Wiring
end MDS.BoxLimit
