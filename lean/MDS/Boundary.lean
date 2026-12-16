import MDS.Signs
import MDS.Sweep
namespace MDS.Sweep.Split
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {s h R : Nat} {A K : Type} [Field K] (d : Split s h)

/-- The signed contribution of one complete flow to one boundary entry. -/
noncomputable def term (C D : Code h A) (H L : Box s R → Fin h → Wire A)
    (b : d.Incoming R A) (o : d.Outgoing R A) (sign : d.Flow R A → K)
    (x : d.Flow R A) : K := by
  classical
  exact if d.Valid C D H L b x ∧ d.output x = o then sign x else 0

noncomputable def coeff (C D : Code h A) (H L : Box s R → Fin h → Wire A)
    (b : d.Incoming R A) (sign : d.Flow R A → K) (xs : List (d.Flow R A))
    (o : d.Outgoing R A) : K :=
  (xs.map (d.term C D H L b o sign)).sum

/-- A finite enumeration without duplicates suffices. The sign is any
    ±1 function of the complete flow; no independence is needed here. -/
theorem signedBoundary (C D : Code h A) (c : Completes C) (dc : Completes D)
    (H L : Box s R → Fin h → Wire A) (b : d.Incoming R A)
    (sign : d.Flow R A → K) (unit : ∀ x, sign x = 1 ∨ sign x = -1)
    (xs : List (d.Flow R A)) (nd : xs.Nodup) (covers : ∀ x, x ∈ xs) :
    ∃ o, (d.coeff C D H L b sign xs o = 1 ∨ d.coeff C D H L b sign xs o = -1) ∧
      ∀ u, u ≠ o → d.coeff C D H L b sign xs u = 0 := by
  classical
  obtain ⟨x,hx,only⟩ := d.sweep C D c dc H L b
  have eq (o : d.Outgoing R A) :
      d.coeff C D H L b sign xs o = d.term C D H L b o sign x := by
    apply MDS.Signs.single xs nd x _ _ (covers x)
    intro y _ hy
    have invalid : ¬ d.Valid C D H L b y := fun h => hy (only y h)
    simp [term, invalid]
  refine ⟨d.output x, ?_, ?_⟩
  · rw [eq]
    simpa [term,hx] using unit x
  · intro u hu
    rw [eq]
    simp [term, Ne.symm hu]
end MDS.Sweep.Split
