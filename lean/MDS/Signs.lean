import MDS.Correlation
namespace MDS.Signs
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R]

/-- Exhaustive sum over n independent signs. -/
def cube : Nat → (List Bool → R) → R
  | 0, f => f []
  | n+1, f => cube n (fun s => f (false::s)) + cube n (fun s => f (true::s))

/-- A mask records which sign variables occur in an internal assignment. -/
def character (R : Type) [Field R] : List Bool → List Bool → R
  | a::u, b::s => (if a && b then -1 else 1) * character R u s
  | _, _ => 1

theorem cube_mul (n : Nat) (a : R) (f : List Bool → R) :
    cube n (fun s => a * f s) = a * cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; grind

theorem cube_add (n : Nat) (f g : List Bool → R) :
    cube n (fun s => f s + g s) = cube n f + cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cube, ih]; grind

theorem orthogonal (n : Nat) (u v : List Bool) (hu : u.length = n) (hv : v.length = n) :
    cube n (fun s => character R u s * character R v s) =
      if u = v then (2:R)^n else 0 := by
  induction n generalizing u v with
  | zero =>
    cases u <;> cases v <;> simp_all [cube, character, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
    cases v with
    | nil => simp at hv
    | cons b v =>
    simp only [List.length_cons, Nat.succ.injEq] at hu hv
    have hh := ih u v hu hv
    let f := fun s => character R u s * character R v s
    have step (t : Bool) :
        cube n (fun s => character R (a::u) (t::s) * character R (b::v) (t::s)) =
        ((if a && t then -1 else 1:R) * (if b && t then -1 else 1)) * cube n f := by
      rw [← cube_mul]
      congr 1
      funext s
      simp only [character, f]
      grind
    rw [cube, step, step]
    unfold f
    rw [hh, Semiring.pow_succ]
    cases a <;> cases b <;> by_cases h : u = v <;> simp [h] <;> grind

variable {A : Type}

theorem cube_sum (n : Nat) (xs : List A) (f : A → List Bool → R) :
    cube n (fun s => (xs.map fun i => f i s).sum) = (xs.map fun i => cube n (f i)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction n with
    | zero => rfl
    | succ n ih => rw [cube, ih]; grind
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, cube_add, ih]

theorem mul_sum (xs : List A) (c : R) (f : A → R) :
    c * (xs.map f).sum = (xs.map fun i => c * f i).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Semiring.left_distrib, ih]

theorem single (xs : List A) (nd : xs.Nodup) (a : A) (f : A → R)
    (zero : ∀ i ∈ xs, i ≠ a → f i = 0) (ha : a ∈ xs) :
    (xs.map f).sum = f a := by
  induction xs with
  | nil => simp at ha
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    by_cases h : i = a
    · subst i
      have hz : ∀ j ∈ l, f j = 0 := by
        intro j hj
        exact zero j (by simp [hj]) (by intro e; exact hn (e ▸ hj))
      have aux : ∀ k : List A, (∀ j ∈ k, f j = 0) → (k.map f).sum = 0 := by
        intro k
        induction k with
        | nil => intro; rfl
        | cons j k hk =>
          intro h
          rw [List.map_cons, List.sum_cons, h j (by simp), hk (fun x hx => h x (by simp [hx]))]
          grind
      rw [aux l hz]; grind
    · rw [zero i (by simp) h, ih hd (fun j hj => zero j (by simp [hj])) (by grind)]
      grind

def amp (xs : List A) (mask : A → List Bool) (c : A → R) (s : List Bool) : R :=
  (xs.map fun i => c i * character R (mask i) s).sum

/-- A bilinear identity. Apply twice to real and imaginary parts.
    Coefficients may already incorporate any fixed edge permutations. -/
theorem secondMoment (n : Nat) (xs : List A) (nd : xs.Nodup)
    (mask : A → List Bool) (len : ∀ i, (mask i).length = n)
    (inj : ∀ i j, mask i = mask j → i = j) (c d : A → R) :
    cube n (fun s => amp xs mask c s * amp xs mask d s) =
      (2:R)^n * (xs.map fun i => c i * d i).sum := by
  have pair (i j : A) :
      cube n (fun s => d j * character R (mask j) s * (c i * character R (mask i) s)) =
      (d j * c i) * (if mask j = mask i then (2:R)^n else 0) := by
    rw [← orthogonal n (mask j) (mask i) (len j) (len i), ← cube_mul]
    congr 1
    funext s
    grind
  have diag (j : A) (hj : j ∈ xs) :
      cube n (fun s => d j * character R (mask j) s * amp xs mask c s) =
      (2:R)^n * (c j * d j) := by
    unfold amp
    simp only [mul_sum, cube_sum, pair]
    rw [single xs nd j _ ?_ hj]
    · simp; grind
    · intro i _ h
      have hm : mask j ≠ mask i := fun e => h (inj j i e).symm
      simp [hm, Semiring.mul_zero]
  have eq (s : List Bool) :
      amp xs mask c s * amp xs mask d s =
      (xs.map fun j => d j * character R (mask j) s * amp xs mask c s).sum := by
    unfold amp
    rw [mul_sum]
    congr 1
    apply List.map_congr_left
    intro j _
    grind
  simp only [eq, cube_sum]
  rw [mul_sum]
  congr 1
  exact List.map_congr_left diag

/- Each wire independently signs every symbol. The mask of an
    assignment chooses precisely its own symbol on each wire. -/
variable {E X : Type} [DecidableEq X]
def oneHot (slots : List (E × X)) (x : E → X) : List Bool :=
  slots.map fun p => decide (x p.1 = p.2)

theorem distinguish (slots : List (E × X)) (all : ∀ e a, (e,a) ∈ slots)
    (x y : E → X) (he : oneHot slots x = oneHot slots y) : x = y := by
  funext e
  unfold oneHot at he
  have ha := List.map_inj_left.mp he (e, x e) (all e (x e))
  simpa [eq_comm] using ha

theorem signedWires (slots : List (E × X)) (all : ∀ e a, (e,a) ∈ slots)
    (xs : List (E → X)) (nd : xs.Nodup) (c d : (E → X) → R) :
    cube slots.length (fun s => amp xs (oneHot slots) c s * amp xs (oneHot slots) d s) =
      (2:R)^slots.length * (xs.map fun i => c i * d i).sum :=
  secondMoment slots.length xs nd (oneHot slots) (fun _ => by simp [oneHot])
    (distinguish slots all) c d
end MDS.Signs
