import MDS.Mesh
import MDS.Costs
import MDS.Precision
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open MDS.Geometry

/-- Finite data at the dyadic scale r. sites counts blocks before
    replication. N=sites*r² and V=sites*r³. All costs are unnormalised. -/
structure Stage (R : Type) [Field R] (k : Nat) where
  cs : List (Chamber R (side k))
  sites : Nat
  pos : 0 < sites
  common : ∀ D ∈ cs, D.O.length = sites
  moved : R
  cost : R
  err : R
  boundaryBits : Nat
  cutoff : Nat

namespace Stage
variable {k : Nat} (x : Stage R k)
def N := x.sites * side k * side k
def V := x.N * side k

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem vol : x.V = x.sites * copies k := by
  unfold V N copies
  simp [Nat.pow_succ, Nat.mul_assoc]

theorem sidePos (j : Nat) : 0 < (side j:R) := by
  have t := grow j
  have h := castMono (R:=R) (show 1 ≤ side j by omega)
  rw [Semiring.natCast_one] at h
  grind

theorem normPos : 0 < (x.N:R) := by
  have h := castMono (R:=R) (show 1 ≤ x.sites from x.pos)
  rw [Semiring.natCast_one] at h
  unfold N
  rw [Semiring.natCast_mul, Semiring.natCast_mul]
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (sidePos k)) (sidePos k)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem rawFlux : (copies k:R) * external x.cs = (x.V:R) * source x.cs := by
  rw [flux x.cs x.sites x.common, x.vol, Semiring.natCast_mul]
  grind

/-- Overhead for summing (t+1)^sites count tables. -/
theorem cheap {lg : R → R} (g : LogLaw lg) {tree ρ : R} (ht : 0 ≤ tree)
    (scale : 3*tree < ρ*(side k:R)) :
    tree * (x.sites:R) * lg ((copies k:R)+1) ≤ (x.N:R)*ρ := by
  have ns := natNonneg (R:=R) x.sites
  have pos : 0 ≤ tree * (x.sites:R) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left ns ht
    grind
  have left := OrderedRing.mul_le_mul_of_nonneg_left (tableBits g k) pos
  have hs : 0 ≤ (x.sites:R)*(side k:R) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (natNonneg (R:=R) (side k)) ns
    grind
  have right := OrderedRing.mul_le_mul_of_nonneg_left (show 3*tree ≤ ρ*(side k:R) by grind) hs
  unfold N
  rw [Semiring.natCast_mul, Semiring.natCast_mul]
  grind

end Stage

/-- These are the finite analytic obligations. C is an upper bound on
    boundary bits per N. T is the first discarded number of defects.
    Each retained table is charged at its actual local defect counts.
    ρ bounds probe slack and each normalized mesh displacement loss. -/
structure BoundsAt {k : Nat} (lg : R → R) (x : Stage R k)
    (target a full c probe ρ tree C l : R) : Prop where
  error_nonneg : 0 ≤ x.err
  integral : source x.cs = target + probe
  mesh : Nonempty (Mesh x.cs (copies k) x.moved ρ)
  lengths : ∀ D ∈ x.cs, 0 ≤ D.bits
  round : (x.boundaryBits:R) ≤ (copies k:R)*(x.cs.map inputBits).sum + 1
  fixed : (x.cs.map fixedBits).sum + 1 ≤ C
  discard : l*(x.V:R) ≤ (x.cutoff:R)
  assembly : Nonempty (Assembly lg x.sites (copies k) (side k:R) (x.N:R)
    x.cost a full c probe ρ tree l)

structure FiniteAt {k : Nat} (lg : R → R) (x : Stage R k)
    (target a full c probe ρ tree C l ε : R) : Prop
    extends BoundsAt lg x target a full c probe ρ tree C l where
  rms : x.err ≤ (2:R)^x.boundaryBits * tailWeight (1+ε) ε x.cutoff x.V 0

def Tiny (X : ∀ k, Stage R k) : Prop :=
  ∀ m : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀,
    (2:R)^(m*(X k).N) * (X k).err ≤ 1

/-- Upstream boundary comparison on a fixed mesh. Its premise must
    come from the actual network, including a common boundary tensor. -/
def Transfer (X : ∀ k, Stage R k) : Prop :=
  Tiny X → ∀ η : R, 0 < η → ∃ k₀ : Nat, ∀ k ≥ k₀,
    (X k).moved ≤ (X k).cost + ((X k).N:R)*η

variable {lg : R → R} {X : ∀ k, Stage R k}
    {target a full c probe ρ tree C l ε : R}

theorem BoundsAt.bits {k : Nat} {x : Stage R k}
    (h : BoundsAt lg x target a full c probe ρ tree C l) :
    (x.boundaryBits:R) ≤ (x.N:R)*C := by
  have s := allPorts x.cs x.sites h.lengths x.common
  have b := OrderedRing.mul_le_mul_of_nonneg_left s (natNonneg (R:=R) (copies k))
  have eq : (copies k:R) * (x.sites:R) = (side k:R) * (x.N:R) := by
    have hv := congrArg (fun m : Nat => (m:R)) x.vol
    change (x.V:R) = ((x.sites * copies k:Nat):R) at hv
    unfold Stage.V at hv
    rw [Semiring.natCast_mul,Semiring.natCast_mul] at hv
    grind
  have np := x.normPos
  have nl := castMono (R:=R) (show 1 ≤ x.N by
    have ns := x.pos
    have r := grow k
    unfold Stage.N
    exact Nat.mul_pos (Nat.mul_pos ns (by omega)) (by omega))
  rw [Semiring.natCast_one] at nl
  have u := OrderedRing.mul_le_mul_of_nonneg_left h.fixed (show 0 ≤ (x.N:R) by grind)
  have r := h.round
  have d : (copies k:R)*(x.cs.map inputBits).sum ≤ (x.N:R)*(x.cs.map fixedBits).sum := by
    apply cancel (Stage.sidePos (R:=R) k)
    grind
  grind

theorem negligible (arch : Arch R) (g : LogLaw lg)
    (he : 0 ≤ ε) (hl : lg (1+3*ε) < l)
    (h : ∀ k, FiniteAt lg (X k) target a full c probe ρ tree C l ε) :
    Tiny X := by
  intro m
  obtain ⟨k₀,hk⟩ := large arch (show 0 < l-lg (1+3*ε) by grind) (C+(m:R))
  refine ⟨k₀,?_⟩
  intro k hkk
  have f := h k
  apply smallTail g he f.discard _ f.rms
  have h1 := OrderedRing.mul_lt_mul_of_pos_left (hk k hkk) (X k).normPos
  have h2 := f.toBoundsAt.bits
  unfold Stage.V
  rw [Semiring.natCast_mul, Semiring.natCast_mul]
  grind

theorem movedLower {k : Nat} {x : Stage R k}
    (h : FiniteAt lg x target a full c probe ρ tree C l ε) :
    (x.N:R)*(target + probe) ≤ x.moved + (x.N:R)*ρ := by
  have z := (Classical.choice h.mesh).loss h.lengths x.common
  have eq := congrArg (fun m : Nat => (m:R)) x.vol
  change (x.V:R) = ((x.sites * copies k:Nat):R) at eq
  rw [Stage.V, Semiring.natCast_mul, Semiring.natCast_mul] at eq
  rw [x.rawFlux, h.integral, Stage.V, Semiring.natCast_mul] at z
  apply cancel (Stage.sidePos (R:=R) k)
  grind

theorem cheapUpper {k : Nat} {x : Stage R k} {loss : R}
    (g : LogLaw lg) (ha : 0 ≤ a) (hp : 0 ≤ full) (hr : 0 < ρ)
    (ht : 0 ≤ tree) (hscale : 3*tree < ρ*(side k:R)) (hl : l*full ≤ loss)
    (h : FiniteAt lg x target a full c probe ρ tree C l ε) :
    x.cost ≤ (x.N:R)*(a+probe+loss+c+3*ρ) := by
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left (x.cheap g ht hscale)
    (natNonneg (R:=R) (side k))
  have h5 := (Classical.choice h.assembly).bound g ha hp (by grind) ht (natNonneg (side k)) hl
  rw [← Semiring.natCast_mul,← x.vol] at h5
  have eq : (x.V:R) = (x.N:R)*(side k:R) := Semiring.natCast_mul _ _
  rw [eq] at h5
  apply cancel (Stage.sidePos (R:=R) k)
  grind

theorem ladder (arch : Arch R) (g : LogLaw lg) {loss : R}
    (he : 0 ≤ ε) (hl : lg (1+3*ε) < l) (ha : 0 ≤ a) (hp : 0 ≤ full)
    (hr : 0 < ρ) (ht : 0 ≤ tree) (hcost : l*full ≤ loss)
    (f : ∀ k, FiniteAt lg (X k) target a full c probe ρ tree C l ε)
    (transfer : Transfer X) :
    ∃ z u : R, target+probe ≤ z+3*ρ ∧ z ≤ u+3*ρ ∧
      u ≤ a+probe+loss+c+3*ρ := by
  obtain ⟨i,hi⟩ := transfer (negligible arch g he hl f) ρ hr
  obtain ⟨j,hj⟩ := large arch hr (3*tree)
  let k := i+j
  have h₁ := movedLower (f k)
  have h₂ := hi k (by unfold k; omega)
  have h₃ := cheapUpper g ha hp hr ht (hj k (by unfold k; omega)) hcost (f k)
  let n := ((X k).N:R)
  have np : 0 < n := (X k).normPos
  have inv : n*n⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have norm (v : R) : n*(n⁻¹*v) = v := by rw [← Semiring.mul_assoc, inv]; grind
  refine ⟨n⁻¹*(X k).moved,n⁻¹*(X k).cost,?_,?_,?_⟩
  · have h' : target+probe ≤ n⁻¹*(X k).moved + ρ := by
      apply cancel np
      rw [Semiring.left_distrib n (n⁻¹*(X k).moved) ρ, norm]
      exact h₁
    grind
  · have h' : n⁻¹*(X k).moved ≤ n⁻¹*(X k).cost + ρ := by
      apply cancel np
      rw [Semiring.left_distrib, norm, norm]
      exact h₂
    grind
  · apply cancel np
    rw [norm]
    exact h₃

end MDS.BoxLimit
