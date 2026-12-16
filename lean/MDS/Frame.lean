import MDS.Average
namespace MDS.BoxLimit
open Lean.Grind Std MDS.Sweep MDS.Geometry MDS.Signs
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] {A O : Type}

/-- A code block and check in one chamber, with one fixed choice of wires. -/
structure Piece where
  s : Nat
  h : Nat
  r : Nat
  E : Type
  split : Split s h
  C : Code h E
  D : Code h E
  block : Completes C
  check : Completes D
  H : Box s r → Fin h → Wire E
  L : Box s r → Fin h → Wire E

namespace Piece
variable (t : Piece)
abbrev Input := t.split.Incoming t.r t.E
abbrev Flow := t.split.Flow t.r t.E
def ok (b : t.Input) (x : t.Flow) := t.split.Valid t.C t.D t.H t.L b x
theorem solve (b : t.Input) : MDS.Sweep.Unique (t.ok b) :=
  t.split.sweep t.C t.D t.block t.check t.H t.L b
end Piece

/-- Independent pieces include all probes and physical copies. -/
structure Bundle where
  ι : Type
  piece : ι → Piece

namespace Bundle
variable (t : Bundle)
abbrev Input := ∀ i, (t.piece i).Input
abbrev Flow := ∀ i, (t.piece i).Flow
def ok (b : t.Input) (x : t.Flow) := ∀ i, (t.piece i).ok (b i) (x i)
theorem solve (b : t.Input) : MDS.Sweep.Unique (t.ok b) :=
  parallel (fun i => (t.piece i).ok (b i)) (fun i => (t.piece i).solve (b i))
end Bundle

def cross (os : List O) (xs : List A) := os.flatMap fun o => xs.map (Prod.mk o)

/-- Coordinate change for a single permutation. The list of pairs of
    boundary and inner words is partitioned by incoming word. The two
    directions of the encoding apply only to compatible labels.
    No counting or uniqueness hypothesis on the compatible pairs. -/
structure Chart (os : List O) (xs : List A) (f : O → A → R) (bits : Nat)
    [LE R] where
  t : Bundle
  bs : List t.Input
  complete : ∀ b, b ∈ bs
  distinct : bs.Nodup
  size : (bs.length:R) ≤ (2:R)^bits * (2:R)^bits
  rows : t.Input → List (O × A)
  input : O → t.Input
  fiber : ∀ b o x, (o,x) ∈ rows b ↔ o ∈ os ∧ input o = b ∧ x ∈ xs
  partition : (cross os xs).Perm (bs.flatMap rows)
  nd : ∀ b, (rows b).Nodup
  read : t.Input → O × A → t.Flow
  write : t.Input → t.Flow → O × A
  fits : ∀ b x, t.ok b x → write b x ∈ rows b ∧
    (f (write b x).1 (write b x).2 = 1 ∨ f (write b x).1 (write b x).2 = -1)
  recover : ∀ b z, z ∈ rows b → f z.1 z.2 ≠ 0 →
    t.ok b (read b z) ∧ write b (read b z) = z

theorem flattenSum {I J : Type} (is : List I) (rows : I → List J) (f : J → R) :
    ((is.flatMap rows).map f).sum = (is.map fun i => ((rows i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.map_append,sumApp,ih,List.map_cons,List.sum_cons]

theorem signUnit (u s : List Bool) :
    character R u s = 1 ∨ character R u s = -1 := by
  induction u generalizing s with
  | nil => simp [character]
  | cons a u ih =>
    cases s with
    | nil => simp [character]
    | cons b s =>
      rw [character]
      have := ih s
      split <;> grind

namespace Chart
variable [LE R] {os : List O} {xs : List A} {f : O → A → R} {bits : Nat}
    (g : Chart os xs f bits)

theorem one (b : g.t.Input) :
    ((g.rows b).map fun z => f z.1 z.2 * f z.1 z.2).sum = 1 := by
  obtain ⟨x,hx,honly⟩ := g.t.solve b
  obtain ⟨hm,hs⟩ := g.fits b x hx
  rw [single _ (g.nd b) (g.write b x) _ _ hm]
  · rcases hs with h|h <;> rw [h] <;> grind
  · intro z hz ne
    by_cases h : f z.1 z.2 = 0
    · rw [h]; grind
    obtain ⟨ok,back⟩ := g.recover b z hz h
    rw [honly _ ok] at back
    exact False.elim (ne back.symm)

theorem count :
    (os.map fun o => (xs.map fun x => f o x * f o x).sum).sum = (g.bs.length:R) := by
  have e := permSum (g.partition.map fun z => f z.1 z.2 * f z.1 z.2)
  rw [flattenSum] at e
  unfold cross at e
  rw [flattenSum] at e
  simp only [List.map_map, Function.comp_def, g.one, sumConst] at e
  grind
/-- Each input determines one external word with coefficient ±1.
    The signed coefficient on the left contains no direction data. -/
def Rigid (v : O → R) : Prop :=
  ∀ b : g.t.Input, ∃ o ∈ os, g.input o = b ∧ (v o = 1 ∨ v o = -1) ∧
    ∀ u ∈ os, g.input u = b → u ≠ o → v u = 0

theorem project (nd : xs.Nodup) (mask : A → List Bool) (s : List Bool) :
    g.Rigid (fun o => amp xs mask (f o) s) := by
  intro b
  obtain ⟨x,hx,honly⟩ := g.t.solve b
  obtain ⟨hm,hs⟩ := g.fits b x hx
  generalize hw : g.write b x = z at hm hs
  obtain ⟨o,a⟩ := z
  obtain ⟨ho,hb,ha⟩ := (g.fiber b o a).mp hm
  have uniq (u : O) (hu : u ∈ os) (bu : g.input u = b)
      (y : A) (hy : y ∈ xs) (e : f u y ≠ 0) : (u,y) = (o,a) := by
    obtain ⟨ok,back⟩ := g.recover b (u,y) ((g.fiber b u y).mpr ⟨hu,bu,hy⟩) e
    rw [honly _ ok,hw] at back
    exact back.symm
  refine ⟨o,ho,hb,?_,?_⟩
  · have val : amp xs mask (f o) s = f o a * character R (mask a) s := by
      refine single xs nd a _ ?_ ha
      intro y hy ne
      have zero : f o y = 0 := Classical.byContradiction
        (fun e => ne (congrArg Prod.snd (uniq o ho hb y hy e)))
      rw [zero]; grind
    dsimp only
    rw [val]
    change f o a = 1 ∨ f o a = -1 at hs
    have := signUnit (R:=R) (mask a) s
    grind
  · intro u hu bu ne
    have h : ∀ y ∈ xs, f u y * character R (mask y) s = 0 := by
      intro y hy
      have zero : f u y = 0 := Classical.byContradiction
        (fun e => ne (congrArg Prod.fst (uniq u hu bu y hy e)))
      rw [zero]; grind
    dsimp only [amp]
    have zz : xs.map (fun y => f u y * character R (mask y) s) = xs.map (fun _ => (0:R)) :=
      List.map_congr_left h
    rw [zz, sumConst]
    grind
end Chart
end MDS.BoxLimit
