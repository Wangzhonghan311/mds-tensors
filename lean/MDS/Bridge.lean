import MDS.Stage
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open MDS.Geometry

variable {A I : Type}

/-- Input contract for the finite network plus the upstream flux lemma.
    f is the star bound per power. No normalized asymptotic price
    inequality is included among these hypotheses. -/
def Boxes (lg : R → R) (w c f : R) (gram : Nat → A → A → R)
    (pool : Nat → List A) (price : Nat → List A → R) : Prop :=
  0 ≤ f ∧ ∀ l ε s : R, 0 < ε → 3*ε < 1 → 0 < l → l < 1 →
    lg (1+3*ε) < l → 1 ≤ s → s*ε*ε = 1 →
    ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      s * energy (gram b) xs ≤ (xs.length:R)^2 →
      0 ≤ price b xs ∧ ∀ ρ : R, 0 < ρ →
        ∃ (probe tree C : R) (X : ∀ k, Stage R k), 0 ≤ tree ∧
          (∀ k, FiniteAt lg (X k) ((b:R)*w) (price b xs) ((b:R)*f) c
            probe ρ tree C l ε) ∧ Transfer X

theorem toFlux (arch : Arch R) {lg : R → R} (g : LogLaw lg)
    {w c f : R} {gram : Nat → A → A → R} {pool : Nat → List A}
    {price : Nat → List A → R} (h : Boxes lg w c f gram pool price) :
    FluxInput w c gram pool price := by
  intro δ hd
  obtain ⟨l,ε,s,he,he',hl,hl',gap,fee,hs,eq⟩ := precision arch g hd f
  refine ⟨s,hs,?_⟩
  intro b hb xs mem len err η hη
  obtain ⟨ha,run⟩ := h.2 l ε s he he' hl hl' gap hs eq b hb xs mem len err
  let ρ := (3:R)⁻¹ * η
  have hp : 0 < ρ := OrderedRing.mul_pos (invpos (by grind)) hη
  have hs3 : 3*ρ = η := by
    unfold ρ
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (by grind)]
    grind
  obtain ⟨p,t,C,X,ht,finite,law⟩ := run ρ hp
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h.1 (natNonneg (R:=R) b)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left fee (natNonneg (R:=R) b)
  refine ⟨p,?_⟩
  rw [← hs3]
  exact ladder arch g (by grind) gap ha (by grind) hp ht (by grind) finite law

theorem networkFromBoxes {lg : R → R} (arch : Arch R) (glog : LogLaw lg)
    {w c F width base B L : R} (hf : 0 < F) (hf1 : F ≤ 1)
    (hw : 0 ≤ width) (hl : 0 < L)
    (coords : Nat → List I) (v : Nat → A → I → R) (pool : Nat → List A)
    (price : Nat → List A → R)
    (orbit : ∀ b : Nat, 0 < b → pool b ≠ [] ∧
      (∀ i, aggregate (v b) (pool b) i = 0) ∧
      (∀ a ∈ pool b, dot (coords b) (v b a) (v b a) ≤ (F⁻¹)^b))
    (spec : ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      price b xs ≤ (b:R)*base + width*lg (xs.length:R))
    {f : R} (box : Boxes lg w c f (fun b => gramOf (coords b) (v b)) pool price)
    (branch : base ≤ B + width * lg L) :
    w ≤ B + width * lg (L * F⁻¹) := by
  exact networkBound arch glog hf hf1 hw hl coords v pool price orbit spec
    (toFlux arch glog box) branch

end MDS.BoxLimit
