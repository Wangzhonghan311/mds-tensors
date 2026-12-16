import MDS.Factors
import MDS.Bridge
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open MDS.Geometry

/-- Norms of the truncated tensor product with n remaining slots and j
    defects already selected. Only the one-step triangle inequality and
    base norms are external. -/
structure Recurrence (ε : R) (T : Nat) (d : Nat → Nat → R) : Prop where
  nn : ∀ n j, 0 ≤ d n j
  zero : ∀ j, d 0 j ≤ if T ≤ j then 1 else 0
  step : ∀ n j, d (n+1) j ≤ (1+ε)*d n j + ε*d n (j+1)

theorem Recurrence.upper {ε : R} {T : Nat} {d : Nat → Nat → R}
    (h : Recurrence ε T d) (he : 0 ≤ ε) (n j : Nat) :
    d n j ≤ tailWeight (1+ε) ε T n j := by
  induction n generalizing j with
  | zero => exact h.zero j
  | succ n ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_left (ih j) (show 0 ≤ 1+ε by grind)
    have b := OrderedRing.mul_le_mul_of_nonneg_left (ih (j+1)) he
    have c := h.step n j
    rw [tailWeight]
    grind

/-- Common geometric data plus all choices of local permutations and
    signs. Actual norms and charge may vary with the choice. -/
structure Trial (R : Type) [Field R] [LE R] (k : Nat) where
  A : Type
  B : Type
  P : Type
  W : Wiring R A B P
  bits : Nat
  V : Nat
  T : Nat
  d : Nat → Nat → R
  factors : W.Factors (d V 0) bits
  atChoice : P → List Bool → Stage R k

namespace Trial
variable {k : Nat} (q : Trial R k)

def possible (x : Stage R k) : Prop :=
  ∃ (p : q.P) (hp : p ∈ q.W.choices) (s : List Bool), s.length = q.W.n ∧
    x = q.atChoice p s ∧ q.factors.Readable p hp s

/-- The product norm identity (or its one-sided bound) is BEFORE
    signs/permutations, and does not ask for a good choice. -/
structure Valid (lg : R → R) (target a full c probe ρ tree C l ε : R) : Prop where
  recursion : Recurrence ε q.T q.d
  realize : ∀ p ∈ q.W.choices, ∀ s : List Bool, s.length = q.W.n →
    let x := q.atChoice p s
    x.boundaryBits = q.bits ∧ x.V = q.V ∧ x.cutoff = q.T ∧
    x.err*x.err = q.W.normSq p s ∧
    BoundsAt lg x target a full c probe ρ tree C l

variable {lg : R → R} {target a full c probe ρ tree C l ε : R}
theorem good (v : q.Valid lg target a full c probe ρ tree C l ε) (he : 0 ≤ ε) :
    ∃ x : Stage R k, q.possible x ∧
      FiniteAt lg x target a full c probe ρ tree C l ε := by
  obtain ⟨p,hp,s,hs,ok⟩ := q.W.select (q.W.product q.factors (v.recursion.nn q.V 0))
  obtain ⟨hb,hv,ht,eq,core⟩ := v.realize p hp s hs
  let x := q.atChoice p s
  refine ⟨x,⟨p,hp,s,hs,rfl,q.factors.common p hp s⟩,core,?_⟩
  have hw := unitPow (show (1:R) ≤ 2 by grind) q.bits
  have hpos : 0 ≤ (2:R)^q.bits := by grind
  have nn := OrderedRing.mul_le_mul_of_nonneg_left (v.recursion.nn q.V 0) hpos
  have ub := OrderedRing.mul_le_mul_of_nonneg_left (v.recursion.upper he q.V 0) hpos
  let z := (2:R)^q.bits * q.d q.V 0
  have zn : 0 ≤ z := by unfold z; grind
  have sq : x.err*x.err ≤ z*z := by
    unfold x
    rw [eq]
    exact ok
  have hz : x.err ≤ z := by
    apply Classical.byContradiction
    intro bad
    have hp' : 0 < x.err+z := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show z < x.err by grind) hp'
    grind
  change x.err ≤ (2:R)^x.boundaryBits * tailWeight (1+ε) ε x.cutoff x.V 0
  rw [hb,hv,ht]
  unfold z at hz
  grind
end Trial

variable {A I : Type}

def AllChoices (lg : R → R) (w c f : R) (gram : Nat → A → A → R)
    (pool : Nat → List A) (price : Nat → List A → R) : Prop :=
  0 ≤ f ∧ ∀ l ε s : R, 0 < ε → 3*ε < 1 → 0 < l → l < 1 →
    lg (1+3*ε) < l → 1 ≤ s → s*ε*ε = 1 →
    ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      s * energy (gram b) xs ≤ (xs.length:R)^2 →
      0 ≤ price b xs ∧ ∀ ρ : R, 0 < ρ →
        ∃ (probe tree C : R) (q : ∀ k, Trial R k), 0 ≤ tree ∧
          (∀ k, (q k).Valid lg ((b:R)*w) (price b xs) ((b:R)*f) c
            probe ρ tree C l ε) ∧
          ∀ X : ∀ k, Stage R k, (∀ k, (q k).possible (X k)) → Transfer X


theorem toBoxes {lg : R → R}
    {w c f : R} {gram : Nat → A → A → R} {pool : Nat → List A}
    {price : Nat → List A → R} (h : AllChoices lg w c f gram pool price) :
    Boxes lg w c f gram pool price := by
  refine ⟨h.1,?_⟩
  intro l ε s he he' hl hl' gap hs eq b hb xs mem len err
  obtain ⟨ha,run⟩ := h.2 l ε s he he' hl hl' gap hs eq b hb xs mem len err
  refine ⟨ha,?_⟩
  intro ρ hr
  obtain ⟨p,t,C,q,ht,valid,transfer⟩ := run ρ hr
  have some (k : Nat) := (q k).good (valid k) (by grind)
  let X := fun k => Classical.choose (some k)
  have chosen (k : Nat) := Classical.choose_spec (some k)
  exact ⟨p,t,C,X,ht,fun k => (chosen k).2,transfer X (fun k => (chosen k).1)⟩

theorem networkFromTrials {lg : R → R} (arch : Arch R) (glog : LogLaw lg)
    {w c F width base B L : R} (hf : 0 < F) (hf1 : F ≤ 1)
    (hw : 0 ≤ width) (hl : 0 < L)
    (coords : Nat → List I) (v : Nat → A → I → R) (pool : Nat → List A)
    (price : Nat → List A → R)
    (orbit : ∀ b : Nat, 0 < b → pool b ≠ [] ∧
      (∀ i, aggregate (v b) (pool b) i = 0) ∧
      (∀ a ∈ pool b, dot (coords b) (v b a) (v b a) ≤ (F⁻¹)^b))
    (spec : ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      price b xs ≤ (b:R)*base + width*lg (xs.length:R))
    {f : R} (box : AllChoices lg w c f (fun b => gramOf (coords b) (v b)) pool price)
    (branch : base ≤ B + width * lg L) :
    w ≤ B + width * lg (L * F⁻¹) := by
  exact networkBound arch glog hf hf1 hw hl coords v pool price orbit spec
    (toFlux arch glog (toBoxes box)) branch

end MDS.BoxLimit
