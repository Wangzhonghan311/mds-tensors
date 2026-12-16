import MDS.Surface
import MDS.Precision
namespace MDS.BoxLimit
open Lean.Grind Std MDS.Geometry
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R] {r : Nat}

theorem sumBound {A : Type} (l : List A) (f g : A → R) (a b : R)
    (h : ∀ x ∈ l, a * f x ≤ b * g x) :
    a * (l.map f).sum ≤ b * (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons x l ih =>
    have first := h x (by simp)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    grind

/-- Count all low ports. Summing over all supplied pairs is a safe
    overcount for bounding one input alphabet. -/
noncomputable def inputBits (D : Chamber R r) : R :=
  D.bits * ((List.finRange D.half).map fun j =>
    ((missing D.O D.C (D.d.lo j)).length:R)).sum

def fixedBits (D : Chamber R r) : R :=
  D.bits * (D.half:R) * ((D.half:R)+(D.half:R)) * 2

theorem portBudget (D : Chamber R r) (hn : 0 ≤ D.bits) :
    (r:R) * inputBits D ≤ (D.O.length:R) * fixedBits D := by
  let f := fun j => ((missing D.O D.C (D.d.lo j)).length:R)
  let c := ((D.half:R)+(D.half:R))*2
  have h (j) (_ : j ∈ List.finRange D.half) : (r:R)*f j ≤ (D.O.length:R)*c := by
    have a := castMono (R:=R) (D.surface (D.d.lo j))
    rw [Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_add] at a
    unfold f c
    grind
  have a := sumBound _ f (fun _ => c) _ _ h
  rw [sumConst,List.length_finRange] at a
  have t := OrderedRing.mul_le_mul_of_nonneg_left a hn
  unfold f c at t
  unfold inputBits fixedBits
  grind

theorem allPorts (cs : List (Chamber R r)) (n : Nat)
    (hn : ∀ D ∈ cs, 0 ≤ D.bits) (common : ∀ D ∈ cs, D.O.length = n) :
    (r:R) * (cs.map inputBits).sum ≤ (n:R) * (cs.map fixedBits).sum := by
  apply sumBound
  intro D h
  rw [← common D h]
  exact portBudget D (hn D h)
end MDS.BoxLimit
