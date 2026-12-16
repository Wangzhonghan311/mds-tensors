import MDS.Sweep
import MDS.Signs
namespace MDS.Geometry
open MDS.Sweep Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] {s h r : Nat}

theorem permSum {xs ys : List K} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ a b => exact a.trans b

theorem sumApp (xs ys : List K) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih]; grind

theorem sumConst {X : Type} (xs : List X) (z : K) :
    (xs.map fun _ => z).sum = (xs.length:K)*z := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero]; grind
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ, ih]
    grind

def sites (O : List (Box s r)) (i : Fin s) := O.map fun o => shift o.val i

theorem noRepeat {O : List (Box s r)} (nd : O.Nodup) (i : Fin s) :
    (sites O i).Nodup := by
  induction O with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hd⟩
    intro e
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
    have z : b = a := Subtype.ext (shift_cancel eq)
    exact hn (z ▸ hb)

/-- The actual missing-neighbour predicate, including holes anywhere in a box. -/
noncomputable def missing (O : List (Box s r)) (C : List (Point s)) (i : Fin s) := by
  classical
  exact C.filter fun y => decide (y ∉ sites O i)

theorem splitSum (O : List (Box s r)) (C : List (Point s)) (i : Fin s)
    (no : O.Nodup) (nc : C.Nodup) (cover : ∀ o ∈ O, shift o.val i ∈ C)
    (p : Point s → K) :
    ((missing O C i).map p).sum + ((sites O i).map p).sum = (C.map p).sum := by
  classical
  let pred := fun y => decide (y ∉ sites O i)
  have pp := List.filter_append_perm pred C
  have hd : (C.filter (fun y => !pred y)).Nodup := nc.sublist (List.filter_sublist)
  have eq : (C.filter (fun y => !pred y)).Perm (sites O i) := by
    apply (List.perm_ext_iff_of_nodup hd (noRepeat no i)).mpr
    intro a
    simp [pred]
    intro ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact cover b hb
  have h1 := permSum (pp.map p)
  rw [List.map_append, sumApp, permSum (eq.map p)] at h1
  exact h1

/-- One component and a pair of antipodal chambers. p can be the integral
    of the unscaled projection on the positive chamber. -/
structure Chamber (K : Type) [Field K] (r : Nat) where
  dim : Nat
  half : Nat
  d : Split dim half
  O : List (Box dim r)
  C : List (Point dim)
  no : O.Nodup
  nc : C.Nodup
  full : ∀ o, o ∈ O
  exactC : ∀ y, y ∈ C ↔ ∃ (o : Box dim r) (j : Fin half),
    shift o.val (d.hi j) = y ∨ shift o.val (d.lo j) = y
  p : Point dim → K
  v : Fin dim → K
  linear : ∀ (o : Box dim r) i, p (shift o.val i) = p o.val + v i
  bits : K

namespace Chamber
variable (D : Chamber K r)

theorem incoming (i : Fin D.half) (y : D.d.Check r) :
    y.val ∈ missing D.O D.C (D.d.lo i) ↔ ¬ ∃ o, D.d.low o i = y := by
  classical
  have hc := (D.exactC y.val).mpr y.property
  simp only [missing, List.mem_filter, hc, true_and, decide_eq_true_eq]
  apply not_congr
  constructor
  · intro e
    obtain ⟨o,_,eq⟩ := List.mem_map.mp e
    exact ⟨o, Subtype.ext eq⟩
  · rintro ⟨o,rfl⟩
    exact List.mem_map.mpr ⟨o,D.full o,rfl⟩

noncomputable def face (i : Fin D.dim) : K :=
  ((missing D.O D.C i).map D.p).sum

theorem oneFace (i : Fin D.dim) (cover : ∀ o ∈ D.O, shift o.val i ∈ D.C) :
    D.face i + (D.O.map (fun o => D.p o.val)).sum + (D.O.length:K)*D.v i =
      (D.C.map D.p).sum := by
  have h1 := splitSum D.O D.C i D.no D.nc cover D.p
  simp only [sites, List.map_map, Function.comp_def, D.linear, MDS.sumPair, sumConst] at h1
  unfold face
  grind

theorem twoFaces (j : Fin D.half) :
    D.face (D.d.lo j) - D.face (D.d.hi j) =
    (D.O.length:K) * (D.v (D.d.hi j) - D.v (D.d.lo j)) := by
  have a := D.oneFace (D.d.lo j) (fun o _ => (D.exactC _).mpr ⟨o,j,.inr rfl⟩)
  have b := D.oneFace (D.d.hi j) (fun o _ => (D.exactC _).mpr ⟨o,j,.inl rfl⟩)
  grind

noncomputable def exterior : K :=
  D.bits * ((List.finRange D.half).map fun j =>
    D.face (D.d.lo j) - D.face (D.d.hi j)).sum

def interior : K :=
  D.bits * ((List.finRange D.half).map fun j =>
    D.v (D.d.hi j) - D.v (D.d.lo j)).sum

theorem balance : D.exterior = (D.O.length:K) * D.interior := by
  unfold exterior interior
  simp only [twoFaces, ← MDS.Signs.mul_sum]
  grind
end Chamber

noncomputable def external (cs : List (Chamber K r)) : K :=
  (cs.map Chamber.exterior).sum

def source (cs : List (Chamber K r)) : K :=
  (cs.map Chamber.interior).sum

theorem flux (cs : List (Chamber K r)) (n : Nat) (h : ∀ D ∈ cs, D.O.length = n) :
    external cs = (n:K) * source cs := by
  unfold external source
  rw [MDS.Signs.mul_sum]
  congr 1
  apply List.map_congr_left
  intro D hd
  rw [Chamber.balance, h D hd]

end MDS.Geometry
