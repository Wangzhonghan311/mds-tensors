import Std

/- Algebraic part of the amplification argument, over any Archimedean
   ordered field. No floating point computation or external solver. -/
namespace MDS
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def Arch (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ a b : R, 0 < a → ∃ n : Nat, b < (n : R) * a

structure LogLaw (lg : R → R) : Prop where
  mono : ∀ {x y}, 0 < x → x ≤ y → lg x ≤ lg y
  mul : ∀ {x y}, 0 < x → 0 < y → lg (x*y) = lg x + lg y
  two : lg 2 = 1

theorem unitPow {a : R} (h : 1 ≤ a) (n : Nat) : 1 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    have := OrderedRing.mul_le_mul_of_nonneg_left h
      (show (0:R) ≤ a^n from by grind)
    grind

theorem logPow {lg : R → R} (g : LogLaw lg) {a : R} (h : 1 ≤ a)
    (n : Nat) : lg (a ^ n) = (n : R) * lg a := by
  induction n with
  | zero =>
    have t := g.mul (x:=1) (y:=1) (by grind) (by grind)
    rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
  | succ n ih =>
    have := unitPow h n
    rw [Semiring.pow_succ, g.mul (by grind) (by grind), ih, Semiring.natCast_succ]
    grind

theorem roundSamples (arch : Arch R) {x : R} (hx : 1 ≤ x) :
    ∃ k : Nat, 0 < k ∧ x ≤ (k:R) ∧ (k:R) ≤ 2*x := by
  obtain ⟨n, hn⟩ := arch 1 x (by grind)
  induction n with
  | zero => rw [Semiring.natCast_zero] at hn; grind
  | succ n ih =>
    by_cases h : x < (n:R) * 1
    · exact ih h
    · refine ⟨n+1, by omega, ?_⟩
      rw [Semiring.natCast_succ] at hn ⊢
      grind

variable {A : Type}
-- In an application g(i,j) is the real Gram matrix of centered samples.
def row (g : A → A → R) (a : A) (xs : List A) : R :=
  (xs.map (g a)).sum

def energy (g : A → A → R) (xs : List A) : R :=
  (xs.map fun a => row g a xs).sum

def InPool (xs pool : List A) : Prop := ∀ a ∈ xs, a ∈ pool

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumPair (xs : List A) (f h : A → R) :
    (xs.map (fun i => f i + h i)).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem addEnergy {g : A → A → R} (sym : ∀ a b, g a b = g b a)
    (x : A) (xs : List A) :
    energy g (x::xs) = energy g xs + 2 * row g x xs + g x x := by
  unfold energy
  simp only [List.map_cons, List.sum_cons]
  have aux (a : A) : row g a (x::xs) = g x a + row g a xs := by
    simp [row, sym a x]
  simp only [aux, sumPair]
  unfold row
  grind

theorem rowsZero {g : A → A → R} {pool : List A}
    (sym : ∀ a b, g a b = g b a) (center : ∀ a, row g a pool = 0) (xs : List A) :
    (pool.map (fun i => row g i xs)).sum = 0 := by
  induction xs with
  | nil =>
    suffices h : ∀ l : List A, (l.map (fun _ => (0:R))).sum = 0 by simpa [row] using h pool
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  | cons a xs ih =>
    have aux (i : A) : row g i (a::xs) = g a i + row g i xs := by
      simp [row, sym i a]
    simp only [aux, sumPair, ih]
    have hh := center a
    unfold row at hh
    grind

theorem someNonpos (xs : List A) (f : A → R) (ne : xs ≠ [])
    (h : (xs.map f).sum ≤ 0) : ∃ i ∈ xs, f i ≤ 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : f a ≤ 0
    · exact ⟨a, by simp, ha⟩
    · have hx : xs ≠ [] := by
        intro hc
        subst xs
        simp at h
        grind
      obtain ⟨i, hi, hf⟩ := ih hx (by grind)
      exact ⟨i, by simp [hi], hf⟩

/-- Greedy sampling with replacement, including singular Gram matrices.
    Even positive semidefiniteness is not needed in this direction. -/
theorem sparsify {g : A → A → R} {pool : List A} {v : R}
    (ne : pool ≠ []) (sym : ∀ a b, g a b = g b a)
    (center : ∀ a, row g a pool = 0) (diag : ∀ a ∈ pool, g a a ≤ v)
    (k : Nat) : ∃ xs, InPool xs pool ∧ xs.length = k ∧ energy g xs ≤ (k:R)*v := by
  induction k with
  | zero => exact ⟨[], by simp [InPool], rfl, by rw [Semiring.natCast_zero]; simp [energy]; grind⟩
  | succ k ih =>
    obtain ⟨xs, mem, len, err⟩ := ih
    have hz := rowsZero sym center xs
    obtain ⟨a, ha, low⟩ := someNonpos pool (fun i => row g i xs) ne (by rw [hz]; grind)
    refine ⟨a::xs, ?_, by simp [len], ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hh
      · exact ha
      · exact mem j hh
    · have := diag a ha
      rw [addEnergy sym, Semiring.natCast_succ]
      grind

/-- Average of k samples: relative squared error at most 1/s.  The
    unaveraged energy therefore satisfies s * energy ≤ k². -/
theorem samples {lg : R → R} (arch : Arch R) (glog : LogLaw lg)
    {g : A → A → R} {pool : List A} {v s : R} (hv : 1 ≤ v) (hs : 1 ≤ s)
    (ne : pool ≠ []) (sym : ∀ a b, g a b = g b a)
    (center : ∀ a, row g a pool = 0) (diag : ∀ a ∈ pool, g a a ≤ v) :
    ∃ xs, InPool xs pool ∧ 0 < xs.length ∧ s * energy g xs ≤ (xs.length:R)^2 ∧
      lg (xs.length:R) ≤ 1 + lg s + lg v := by
  have hv' : 0 < v := by grind
  have hs' : 0 < s := by grind
  have hprod := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ s by grind)
  have hp : 1 ≤ s*v := by grind
  obtain ⟨k,hk,lo,hi⟩ := roundSamples arch hp
  obtain ⟨xs,mem,len,e⟩ := sparsify ne sym center diag k
  refine ⟨xs,mem,?_,?_,?_⟩
  · exact len.symm ▸ hk
  · rw [len]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left e (show 0 ≤ s by grind)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ (k:R) from by grind)
    grind
  · rw [len]
    have h := glog.mono (show 0 < (k:R) from by grind) hi
    rw [glog.mul (by grind) (by grind), glog.two, glog.mul hs' hv'] at h
    grind

/-- A scalar consequence of the independent box construction, formulated
    for each fixed precision separately. This is an INPUT, not a theorem
    claiming a tensor model already supplies the construction.
    w = target price, c = fixed selector overhead per box layer.
    The nested quantifiers enforce the mesh / power order of limits. -/
def FluxInput (w c : R) (gram : Nat → A → A → R)
    (pool : Nat → List A) (price : Nat → List A → R) : Prop :=
  ∀ δ : R, 0 < δ → ∃ s : R, 1 ≤ s ∧
    ∀ (b : Nat), 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      s * energy (gram b) xs ≤ (xs.length:R)^2 →
      ∀ η : R, 0 < η → ∃ probe boundary budget : R,
        (b:R)*w + probe ≤ boundary + η ∧
        boundary ≤ budget + η ∧
        budget ≤ price b xs + probe + (b:R)*δ + c + η

theorem removeMesh {x y : R} (h : ∀ η : R, 0 < η → ∃ p z u : R,
      x + p ≤ z + η ∧ z ≤ u + η ∧ u ≤ y + p + η) : x ≤ y := by
  apply Classical.byContradiction
  intro bad
  have hp : 0 < x-y := by grind
  have i : 0 < (4:R)⁻¹ := by
    have he := Field.mul_inv_cancel (show (4:R) ≠ 0 by grind)
    grind
  have e := Field.mul_inv_cancel (show (4:R) ≠ 0 by grind)
  obtain ⟨p,z,u,h1,h2,h3⟩ := h _ (OrderedRing.mul_pos hp i)
  have he : 4*((x-y)*(4:R)⁻¹) = x-y := by
    calc
      _ = (x-y)*(4 * (4:R)⁻¹) := by grind
      _ = x-y := by rw [e]; grind
  grind

theorem amortize (arch : Arch R) {x y : R}
    (h : ∀ δ : R, 0 < δ → ∃ c : R, ∀ n : Nat, 0 < n →
      (n:R)*x ≤ (n:R)*y + (n:R)*δ + c) : x ≤ y := by
  apply Classical.byContradiction
  intro bad
  have hp : 0 < x-y := by grind
  have e := Field.mul_inv_cancel (show (2:R) ≠ 0 by grind)
  have i : 0 < (2:R)⁻¹ := by grind
  let δ := (x-y)*(2:R)⁻¹
  have hd : 0 < δ := OrderedRing.mul_pos hp i
  have he : 2*δ = x-y := by
    calc
      _ = (x-y)*(2 * (2:R)⁻¹) := by unfold δ; grind
      _ = x-y := by rw [e]; grind
  obtain ⟨c,hc⟩ := h δ hd
  obtain ⟨n,hn⟩ := arch δ c hd
  have t := hc (n+1) (by omega)
  rw [Semiring.natCast_succ] at t
  have ht : (n:R)*x = (n:R)*y + 2*((n:R)*δ) := by
    calc
      _ = (n:R)*y + (n:R)*(x-y) := by grind
      _ = _ := by rw [← he]; grind
  grind

/-- Conditional correlation theorem. u is reciprocal squared fidelity.
    orbit, spec, flux are separate mathematical obligations. -/
theorem correlation {lg : R → R} (arch : Arch R) (glog : LogLaw lg)
    {w c u width base : R} (hu : 1 ≤ u) (hw : 0 ≤ width)
    {gram : Nat → A → A → R} {pool : Nat → List A}
    {price : Nat → List A → R}
    (orbit : ∀ b : Nat, 0 < b → pool b ≠ [] ∧
      (∀ i j, gram b i j = gram b j i) ∧
      (∀ i, row (gram b) i (pool b) = 0) ∧
      (∀ i ∈ pool b, gram b i i ≤ u^b))
    (spec : ∀ b : Nat, 0 < b → ∀ xs : List A, InPool xs (pool b) → 0 < xs.length →
      price b xs ≤ (b:R)*base + width*lg (xs.length:R))
    (flux : FluxInput w c gram pool price) :
    w ≤ base + width * lg u := by
  apply amortize arch
  intro δ hδ
  obtain ⟨s,hs,box⟩ := flux δ hδ
  refine ⟨c + width*(1+lg s), ?_⟩
  intro b hb
  obtain ⟨ne,sym,center,diag⟩ := orbit b hb
  obtain ⟨xs,mem,hk,he,hcost⟩ := samples arch glog (unitPow hu b) hs ne sym center diag
  rw [logPow glog hu] at hcost
  have bound : (b:R)*w ≤ price b xs + (b:R)*δ + c := by
    apply removeMesh
    intro η heη
    obtain ⟨p,z,v,h1,h2,h3⟩ := box b hb xs mem hk he η heη
    exact ⟨p,z,v,h1,h2,by grind⟩
  have hprice := spec b hb xs mem hk
  have hscale := OrderedRing.mul_le_mul_of_nonneg_left hcost hw
  grind

end MDS

