import MDS.Correlation
namespace MDS
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

variable {A I : Type}
-- A complex coordinate is split into two real coordinates.
-- v is a centered orbit scaled by the norm of the target.
def dot (coords : List I) (x y : I → R) : R :=
  (coords.map fun i => x i * y i).sum

def gramOf (coords : List I) (v : A → I → R) (a b : A) := dot coords (v a) (v b)

def aggregate (v : A → I → R) (xs : List A) (i : I) : R :=
  (xs.map fun a => v a i).sum

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dot_sym (coords : List I) (x y : I → R) : dot coords x y = dot coords y x := by
  have h : (fun i => x i * y i) = (fun i => y i * x i) := by funext i; grind
  unfold dot
  rw [h]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dot_sum (coords : List I) (x : I → R) (v : A → I → R) (xs : List A) :
    dot coords x (aggregate v xs) = (xs.map fun a => dot coords x (v a)).sum := by
  induction xs with
  | nil =>
    simp [dot, aggregate, Semiring.mul_zero]
    induction coords with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    have h (i : I) : aggregate v (a::l) i = v a i + aggregate v l i := by simp [aggregate]
    simp only [dot, h, Semiring.left_distrib, sumPair]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem energy_norm (coords : List I) (v : A → I → R) (xs : List A) :
    energy (gramOf coords v) xs = dot coords (aggregate v xs) (aggregate v xs) := by
  rw [dot_sum]
  have h (a : A) : dot coords (aggregate v xs) (v a) = row (gramOf coords v) a xs := by
    rw [dot_sym, dot_sum]
    rfl
  simp only [h, energy]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem centered (coords : List I) (v : A → I → R) (pool : List A)
    (h : ∀ i, aggregate v pool i = 0) (a : A) :
    row (gramOf coords v) a pool = 0 := by
  change (pool.map fun b => dot coords (v a) (v b)).sum = 0
  rw [← dot_sum]
  simp only [dot, h, Semiring.mul_zero]
  induction coords with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- Version with explicit vectors rather than abstract Gram matrices.
    The trace-character construction and the spectral estimates are inputs. -/
theorem networkBound {lg : R → R} (arch : Arch R) (glog : LogLaw lg)
    {w c F width base B L : R} (hf : 0 < F) (hf1 : F ≤ 1)
    (hw : 0 ≤ width) (hl : 0 < L)
    (coords : Nat → List I) (v : Nat → A → I → R) (pool : Nat → List A)
    (price : Nat → List A → R)
    (orbit : ∀ b : Nat, 0 < b → pool b ≠ [] ∧
      (∀ i, aggregate (v b) (pool b) i = 0) ∧
      (∀ a ∈ pool b, dot (coords b) (v b a) (v b a) ≤ (F⁻¹)^b))
    (spec : ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      price b xs ≤ (b:R)*base + width*lg (xs.length:R))
    (flux : FluxInput w c (fun b => gramOf (coords b) (v b)) pool price)
    (branch : base ≤ B + width * lg L) :
    w ≤ B + width * lg (L * F⁻¹) := by
  have e := Field.mul_inv_cancel (show F ≠ 0 by grind)
  have hu : 1 ≤ F⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (show F⁻¹ < 1 by grind) hf
    grind
  have h := correlation arch glog hu hw (gram := fun b => gramOf (coords b) (v b))
    (fun b hb => by
      obtain ⟨ne,zero,diag⟩ := orbit b hb
      exact ⟨ne, fun i j => dot_sym _ _ _, centered _ _ _ zero, diag⟩) spec flux
  rw [glog.mul hl (by grind)]
  grind

/-- For every nonnegative integer t below the net shortfall in bits,
    fidelity is strictly below 1/2^t. No inverse logarithm axiom. -/
theorem fidelityDecay {lg : R → R} (glog : LogLaw lg)
    {w F width B L : R} (hf : 0 < F) (hw : 0 ≤ width) (hl : 0 < L)
    (bound : w ≤ B + width * lg (L * F⁻¹))
    (t : Nat) (gap : B + width * (lg L + (t:R)) < w) :
    F * (2:R)^t < 1 := by
  have two := unitPow (show (1:R) ≤ 2 by grind) t
  have e := Field.mul_inv_cancel (show F ≠ 0 by grind)
  have hp : 0 < F⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (show F⁻¹ ≤ 0 by grind) (show 0 ≤ F by grind)
    grind
  rw [glog.mul hl hp] at bound
  have hi : (2:R)^t < F⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have hh := glog.mono hp (show F⁻¹ ≤ (2:R)^t by grind)
    rw [logPow glog (by grind), glog.two] at hh
    have := OrderedRing.mul_le_mul_of_nonneg_left hh hw
    grind
  have := OrderedRing.mul_lt_mul_of_pos_left hi hf
  grind

/-- If the log selector and inverse-fidelity penalties together are
    sublinear and the branch costs have an affine upper envelope,
    the leading rate is at least w. -/
theorem rateLower (arch : Arch R)
    {w rate c width : R} {B penalty : Nat → R}
    (bound : ∀ n : Nat, 0 < n → (n:R)*w ≤ B n + width * penalty n)
    (cost : ∀ n : Nat, 0 < n → B n ≤ (n:R)*rate + c)
    (small : ∀ δ : R, 0 < δ → ∃ d : R, ∀ n : Nat, 0 < n →
      width * penalty n ≤ (n:R)*δ + d) : w ≤ rate := by
  apply amortize arch
  intro δ hd
  obtain ⟨d, h⟩ := small δ hd
  refine ⟨c+d, ?_⟩
  intro n hn
  have := bound n hn
  have := cost n hn
  have := h n hn
  grind

theorem castMono {a b : Nat} (h : a ≤ b) : (a:R) ≤ (b:R) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]; grind
  | succ b ih =>
    by_cases ha : a = b+1
    · rw [ha]; grind
    · have := ih (by omega)
      rw [Semiring.natCast_succ]
      grind

/-- A uniform positive shortfall and eventual sublinear log-selector
    cost force exponential decay with an explicit integer stride. -/
theorem exponential (arch : Arch R) {lg : R → R} (glog : LogLaw lg)
    {w δ width : R} {F B L : Nat → R} (hw : 0 ≤ width) (hd : 0 < δ)
    (pos : ∀ n : Nat, 0 < n → 0 < F n ∧ 0 < L n)
    (bound : ∀ n : Nat, 0 < n →
      (n:R)*w ≤ B n + width * lg (L n * (F n)⁻¹))
    (short : ∀ n : Nat, 0 < n → B n + 2*((n:R)*δ) ≤ (n:R)*w)
    (small : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, width * lg (L n) ≤ (n:R)*ε) :
    ∃ k N : Nat, 0 < k ∧ ∀ n ≥ N, F n * (2:R)^(n/k) < 1 := by
  obtain ⟨k,hk⟩ := arch δ width hd
  have kp : 0 < k := by
    cases k with
    | zero => rw [Semiring.natCast_zero] at hk; grind
    | succ => omega
  obtain ⟨N,hs⟩ := small δ hd
  refine ⟨k,N+k,kp,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  obtain ⟨hf,hl⟩ := pos n hp
  apply fidelityDecay glog hf hw hl (bound n hp)
  have h1 := short n hp
  have h2 := hs n (by omega)
  have ht : 1 ≤ n/k := (Nat.le_div_iff_mul_le kp).mpr (by simp; omega)
  have ht' := castMono (R:=R) ht
  rw [Semiring.natCast_one] at ht'
  have h3 := OrderedRing.mul_lt_mul_of_pos_left hk (show 0 < ((n/k:Nat):R) by grind)
  have h4 := castMono (R:=R) (Nat.div_mul_le_self n k)
  rw [Semiring.natCast_mul] at h4
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by grind)
  grind
end MDS
