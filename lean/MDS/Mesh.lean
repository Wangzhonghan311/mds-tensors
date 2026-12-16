import MDS.Budget
namespace MDS.BoxLimit
open Lean.Grind Std MDS.Geometry MDS.Sweep
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R] {r : Nat}

theorem sumDiff {A : Type} (xs : List A) (f g h : A → R) (a : R)
    (hh : ∀ x ∈ xs, f x - g x ≤ a * h x) :
    (xs.map f).sum - (xs.map g).sum ≤ a * (xs.map h).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons x l ih =>
    have first := hh x (by simp)
    have rest := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    grind

variable (D : Chamber R r)

theorem onePort (i : Fin D.dim) (f g : Point D.dim → R) {κ : R} (hn : 0 ≤ κ)
    (err : ∀ y ∈ D.C, f y - g y ≤ (r:R)*κ) :
    let ys := missing D.O D.C i
    (ys.map f).sum - (ys.map g).sum ≤
      (D.O.length:R) * ((D.half:R)+(D.half:R)) * 2 * κ := by
  classical
  intro ys
  have h (y) (hy : y ∈ ys) : f y - g y ≤ (r:R)*κ*1 := by
    rw [Semiring.mul_one]
    exact err y (List.mem_filter.mp hy).1
  have he := sumDiff ys f g (fun _ => 1) _ h
  rw [sumConst] at he
  have a := castMono (R:=R) (D.surface i)
  rw [Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_add] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_left a hn
  unfold ys at *
  grind

noncomputable def relocated (p : Point D.dim → R) :=
  D.bits * ((List.finRange D.half).map fun j =>
    ((missing D.O D.C (D.d.lo j)).map p).sum -
    ((missing D.O D.C (D.d.hi j)).map p).sum).sum

def Nearby (p : Point D.dim → R) (κ : R) :=
  ∀ y ∈ D.C, D.p y - p y ≤ (r:R)*κ ∧ p y - D.p y ≤ (r:R)*κ

theorem perChamber (p : Point D.dim → R) {κ : R} (hn : 0 ≤ κ)
    (bits : 0 ≤ D.bits) (e : Nearby D p κ) :
    D.exterior - relocated D p ≤ 2*κ*(D.O.length:R)*fixedBits D := by
  let a := (D.O.length:R) * ((D.half:R)+(D.half:R)) * 2 * κ
  let f := fun j => D.face (D.d.lo j) - D.face (D.d.hi j)
  let g := fun j => ((missing D.O D.C (D.d.lo j)).map p).sum -
    ((missing D.O D.C (D.d.hi j)).map p).sum
  have step (j) (_ : j ∈ List.finRange D.half) : f j - g j ≤ (a+a)*1 := by
    have lo := onePort D (D.d.lo j) D.p p hn (fun y hy => (e y hy).1)
    have hi := onePort D (D.d.hi j) p D.p hn (fun y hy => (e y hy).2)
    unfold f g a Chamber.face
    dsimp only at lo hi
    grind
  have sum := sumDiff _ f g (fun _ => 1) _ step
  rw [sumConst,List.length_finRange] at sum
  have h := OrderedRing.mul_le_mul_of_nonneg_left sum bits
  unfold f g a at h
  unfold Chamber.exterior relocated fixedBits
  grind

/-- p stores projections of relocated legs multiplied by r. -/
structure Mesh (cs : List (Chamber R r)) (t : Nat) (moved ρ : R) where
  κ : R
  nn : 0 ≤ κ
  p : (d : Chamber R r) → Point d.dim → R
  near : ∀ d ∈ cs, Nearby d (p d) κ
  fine : 2 * κ * (cs.map fixedBits).sum ≤ ρ
  value : (t:R) * (cs.map fun d => relocated d (p d)).sum = (r:R)*moved

theorem Mesh.loss {cs : List (Chamber R r)} {t n : Nat} {moved ρ : R}
    (m : Mesh cs t moved ρ) (bits : ∀ d ∈ cs, 0 ≤ d.bits)
    (common : ∀ d ∈ cs, d.O.length = n) :
    (t:R) * external cs ≤ (r:R)*moved + (t:R)*(n:R)*ρ := by
  have h (d : Chamber R r) (hd : d ∈ cs) :
      d.exterior - relocated d (m.p d) ≤ 2*m.κ*(n:R)*fixedBits d := by
    rw [← common d hd]
    exact perChamber d (m.p d) m.nn (bits d hd) (m.near d hd)
  have all := sumDiff cs Chamber.exterior (fun d => relocated d (m.p d)) fixedBits _ h
  have a := OrderedRing.mul_le_mul_of_nonneg_left all (natNonneg (R:=R) t)
  have b := OrderedRing.mul_le_mul_of_nonneg_left m.fine (natNonneg (R:=R) n)
  have c := OrderedRing.mul_le_mul_of_nonneg_left b (natNonneg (R:=R) t)
  have eq := m.value
  unfold external
  grind
end MDS.BoxLimit
