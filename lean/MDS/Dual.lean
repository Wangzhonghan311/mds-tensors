import MDS.Sweep
import MDS.Signs
namespace MDS.Sweep
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F] {s h R : Nat}

def pairing (x y : Row h F) : F :=
  ((List.finRange h).map fun i => x i * y i).sum

def basis (i : Fin h) : Row h F := fun j => if i = j then 1 else 0

theorem evaluate (i : Fin h) (x : Row h F) : pairing (basis i) x = x i := by
  unfold pairing
  rw [MDS.Signs.single _ (List.nodup_finRange h) i _ ?_ (List.mem_finRange i)]
  · simp [basis, Semiring.one_mul]
  · intro j _ hij
    simp [basis, Ne.symm hij, Semiring.zero_mul]

theorem represent (f : Row h F → F)
    (add : ∀ x y, f (fun j => x j + y j) = f x + f y)
    (scale : ∀ (c : F) x, f (fun j => c * x j) = c * f x) (x : Row h F) :
    f x = pairing x (fun i => f (basis i)) := by
  let part := fun (xs : List (Fin h)) (j : Fin h) =>
    (xs.map fun i => x i * (basis i) j).sum
  have total : part (List.finRange h) = x := by
    funext j
    unfold part
    rw [MDS.Signs.single _ (List.nodup_finRange h) j _ ?_ (List.mem_finRange j)]
    · simp [basis, Semiring.mul_one]
    · intro i _ hij
      simp [basis, hij, Semiring.mul_zero]
  have go (xs : List (Fin h)) :
      f (part xs) = (xs.map fun i => x i * f (basis i)).sum := by
    induction xs with
    | nil =>
      have z := scale 0 x
      simp only [Semiring.zero_mul] at z
      exact z
    | cons a l ih =>
      have pe : part (a::l) = fun j => x a * basis a j + part l j := by
        funext j
        simp [part]
      rw [pe, add, scale, ih, List.map_cons, List.sum_cons]
  exact (congrArg f total).symm.trans (go _)

/-- The systematic graph of the code in this ordering is x ↦ T x.
    The check reads the complementary half u, then outputs z. -/
def graph (T : Row h F → Row h F) : Code h F := fun x y => y = T x

def dual (C : Code h F) : Code h F :=
  fun u z => ∀ x y, C x y → pairing x z + pairing y u = 0

theorem dual_completes (T : Row h F → Row h F)
    (add : ∀ x y, T (fun j => x j + y j) = fun i => T x i + T y i)
    (scale : ∀ (c : F) x, T (fun j => c * x j) = fun i => c * T x i) :
    Completes (dual (graph T)) := by
  intro u
  let f := fun x => -pairing (T x) u
  refine ⟨fun i => f (basis i), ?_, ?_⟩
  · intro x y hy
    change y = T x at hy
    subst y
    have fa : ∀ x y, f (fun j => x j + y j) = f x + f y := by
      intro a b
      simp only [f, add, pairing, Semiring.right_distrib, MDS.sumPair]
      grind
    have fs : ∀ (c : F) x, f (fun j => c * x j) = c * f x := by
      intro c a
      simp only [f, scale, pairing, Semiring.mul_assoc, ← MDS.Signs.mul_sum]
      grind
    rw [← represent f fa fs x]
    unfold f
    grind
  · intro z ok
    funext i
    have t := ok (basis i) (T (basis i)) rfl
    rw [evaluate] at t
    unfold f
    grind

theorem linearBox (d : Split s h) (T : Row h F → Row h F)
    (add : ∀ x y, T (fun j => x j + y j) = fun i => T x i + T y i)
    (scale : ∀ (c : F) x, T (fun j => c * x j) = fun i => c * T x i)
    (H L : Box s R → Fin h → Wire F) (b : d.Incoming R F) :
    Unique (d.Valid (graph T) (dual (graph T)) H L b) ∧
    Unique (d.Supports (graph T) (dual (graph T)) H L b) :=
  d.boundary (graph T) (dual (graph T)) (fun x => ⟨T x, rfl, fun _ e => e⟩) (dual_completes T add scale) H L b
end MDS.Sweep
