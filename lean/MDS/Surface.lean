import MDS.Geometry
namespace MDS.Geometry
open MDS.Sweep Lean.Grind
variable {K : Type} [Field K] {r s : Nat}

theorem flatLen {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pairsND {A B : Type} (xs : List A) (ys : List B) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun a => ys.map (Prod.mk a)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih hd,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact hy.imp (fun h e => h (congrArg Prod.snd e))
    · intro x h y g e
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp g
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hh
      have h : a = u := congrArg Prod.fst e
      exact hne (h.symm ▸ hu)

def writeAt (o : Point s) (i : Fin s) (a : Nat) : Point s :=
  fun k => if k = i then a else o k

def slab (O : List (Box s r)) (j i : Fin s) (a : Nat) :=
  O.map fun o => ((⟨o.val i,o.property i⟩ : Fin r), shift (writeAt o.val i a) j)

theorem slabCover (O : List (Box s r)) (full : ∀ o, o ∈ O) (o : Box s r)
    (j i : Fin s) (n : Fin r) :
    (n,shift o.val j) ∈ slab O j i (o.val i) := by
  let q : Box s r := ⟨writeAt o.val i n.val,by
    intro k
    unfold writeAt
    split
    · exact n.isLt
    · exact o.property k⟩
  refine List.mem_map.mpr ⟨q,full q,Prod.ext (Fin.ext ?_) ?_⟩
  · simp [q,writeAt]
  · have eq : writeAt q.val i (o.val i) = o.val := by
      funext k
      by_cases e : k = i <;> simp [q,writeAt,e]
    exact congrArg (fun p => shift p j) eq

/-- If o + e_j has no neighbour in direction i, o lies on one
    of two coordinate faces. Includes the one-site case. -/
theorem edge (O : List (Box s r)) (full : ∀ o, o ∈ O) (o : Box s r)
    (j i : Fin s) (miss : shift o.val j ∉ sites O i) :
    o.val i = 0 ∨ o.val j = r-1 := by
  by_cases h : i = j
  · exact False.elim (miss (List.mem_map.mpr ⟨o,full o,by rw [h]⟩))
  apply Classical.byContradiction
  intro bad
  have bound := o.property j
  let q : Box s r := ⟨writeAt (shift o.val j) i (o.val i-1),by
    intro k
    have hk := o.property k
    simp only [writeAt,shift]
    split
    · subst k; omega
    · split
      · subst k; omega
      · omega⟩
  apply miss
  refine List.mem_map.mpr ⟨q,full q,?_⟩
  funext k
  by_cases e : k = i
  · subst k
    simp [q,shift,writeAt,h]; omega
  · simp [q,shift,writeAt,e]

namespace Chamber
variable (D : Chamber K r)
def axes := ((List.finRange D.half).map D.d.hi) ++ ((List.finRange D.half).map D.d.lo)

/-- Explicit surface estimate for any single port. Using pairs with
    Fin r avoids division and asymptotic notation. -/
theorem surface (i : Fin D.dim) :
    r * (missing D.O D.C i).length ≤ (D.half+D.half) * (D.O.length + D.O.length) := by
  classical
  let ms := missing D.O D.C i
  let f := fun j => slab D.O j i 0 ++ slab D.O j j (r-1)
  have nd : ms.Nodup := D.nc.sublist List.filter_sublist
  have sub : ((List.finRange r).flatMap fun n => ms.map (Prod.mk n)) ⊆ D.axes.flatMap f := by
    intro z hz
    obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
    simp only [ms,missing,List.mem_filter,decide_eq_true_eq] at hy
    have rep : ∃ j ∈ D.axes, ∃ o : Box D.dim r, shift o.val j = y := by
      obtain ⟨o,a,h|h⟩ := (D.exactC y).mp hy.1
      · exact ⟨D.d.hi a,List.mem_append_left _ (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩),o,h⟩
      · exact ⟨D.d.lo a,List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩),o,h⟩
    obtain ⟨j,hj,o,rfl⟩ := rep
    refine List.mem_flatMap.mpr ⟨j,hj,?_⟩
    apply List.mem_append.mpr
    rcases edge D.O D.full o j i hy.2 with e|e
    · exact .inl (e ▸ slabCover D.O D.full o j i n)
    · exact .inr (e ▸ slabCover D.O D.full o j j n)
  have le := (pairsND _ _ (List.nodup_finRange r) nd).length_le_of_subset sub
  rw [flatLen _ _ ms.length (by intro a; simp),
      flatLen D.axes f (D.O.length+D.O.length) (by intro j; simp [f,slab])] at le
  simpa [axes,ms] using le

end Chamber
end MDS.Geometry
