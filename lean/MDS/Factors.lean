import MDS.Frame
namespace MDS.BoxLimit
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

open MDS.Geometry

variable {A B P O I : Type}

def sqsum (os : List O) (xs : List A) (v : O → A → R) : R :=
  (os.map fun o => (xs.map fun x => v o x * v o x).sum).sum

def pairs (os : List O) (is : List I) (pair : O → I → B) :=
  os.flatMap fun o => is.map (pair o)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sumPairs (os : List O) (is : List I) (pair : O → I → B)
    (u : O → R) (v : I → R) (f : B → R)
    (hf : ∀ o i, f (pair o i) = u o * v i) :
    ((pairs os is pair).map f).sum = (os.map u).sum * (is.map v).sum := by
  induction os with
  | nil => simp [pairs]; grind
  | cons a l ih =>
    change (((is.map (pair a)) ++ pairs l is pair).map f).sum = _
    rw [List.map_append, sumApp, ih, List.map_map, List.map_cons, List.sum_cons]
    simp only [Function.comp_def, hf, ← MDS.Signs.mul_sum]
    grind

namespace Wiring
variable (W : Wiring R A B P)

/-- Separate external words from real/imaginary components. -/
structure Factors (d : R) (bits : Nat) where
  Out : Type
  Coord : Type
  os : List Out
  is : List Coord
  pair : Out → Coord → B
  layout : W.rows = pairs os is pair
  checks : Out → A → R
  remainders : Coord → A → R
  chk : ∀ o i, W.check (pair o i) = checks o
  rem : ∀ o i, W.residual (pair o i) = remainders i
  ideal : A → R
  relative : sqsum is W.xs remainders =
    (W.xs.map fun x => ideal x * ideal x).sum * (d*d)
  dirs : Nat
  positive : 0 < dirs
  chart : ∀ p ∈ W.choices, Fin dirs → Chart os W.xs
    (fun o x => checks o x * ideal (W.shift p x)) bits
  inputs : ∀ p hp i, Nonempty (chart p hp i).t.Input

namespace Factors
variable {d : R} {b : Nat} {W : Wiring R A B P} (h : W.Factors d b)
def boundary (p : P) (s : List Bool) (o : h.Out) : R :=
  MDS.Signs.amp W.xs W.mask (fun x => h.checks o x * h.ideal (W.shift p x)) s

def Readable (p : P) (hp : p ∈ W.choices) (s : List Bool) : Prop :=
  (∃ o ∈ h.os, h.boundary p s o ≠ 0) ∧
    ∀ i : Fin h.dirs, (h.chart p hp i).Rigid (h.boundary p s)

theorem common (p : P) (hp : p ∈ W.choices) (s : List Bool) : h.Readable p hp s := by
  have all (i : Fin h.dirs) : (h.chart p hp i).Rigid (h.boundary p s) :=
    (h.chart p hp i).project W.distinct W.mask s
  refine ⟨?_,all⟩
  let i : Fin h.dirs := ⟨0,h.positive⟩
  obtain ⟨u⟩ := h.inputs p hp i
  obtain ⟨o,ho,_,hs,_⟩ := all i u
  exact ⟨o,ho,by grind⟩
end Factors

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem factor {d : R} {b : Nat} (h : W.Factors d b) :
    W.total = sqsum h.os W.xs h.checks * sqsum h.is W.xs h.remainders := by
  unfold total sqsum
  rw [h.layout]
  apply sumPairs
  intro o i
  rw [h.chk, h.rem]

theorem count {d : R} {b : Nat} (h : W.Factors d b) :
    sqsum h.os W.xs h.checks * (W.xs.map fun x => h.ideal x * h.ideal x).sum ≤
      (W.choices.length:R) * ((2:R)^b * (2:R)^b) := by
  let J : Wiring R A h.Out P := {W with rows := h.os, check := h.checks, residual := fun _ => h.ideal}
  have he :
      J.total = sqsum h.os W.xs h.checks * (W.xs.map fun x => h.ideal x * h.ideal x).sum := by
    unfold total sqsum
    dsimp [J]
    symm
    rw [show ∀ a b : R, a*b = b*a from by intros; grind, MDS.Signs.mul_sum]
    congr 1
    apply List.map_congr_left
    intros
    grind
  rw [← he, ← J.second]
  change (W.choices.map J.diag).sum ≤ _
  have one (p : P) (hp : p ∈ W.choices) : J.diag p ≤ (2:R)^b * (2:R)^b := by
    let g := h.chart p hp ⟨0,h.positive⟩
    have e : J.diag p = (g.bs.length:R) := g.count
    rw [e]
    exact g.size
  generalize W.choices = ps at one ⊢
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ]
    have aa := one a (by simp)
    have bb := ih (fun p hp => one p (List.mem_cons_of_mem _ hp))
    grind

theorem product {d : R} {b : Nat} (h : W.Factors d b) (nn : 0 ≤ d) :
    W.total ≤ (W.choices.length:R) * (((2:R)^b*d) * ((2:R)^b*d)) := by
  rw [W.factor h, h.relative]
  have t := OrderedRing.mul_le_mul_of_nonneg_left nn nn
  have aux := OrderedRing.mul_le_mul_of_nonneg_left (W.count h) (show 0 ≤ d*d by grind)
  grind

end Wiring
end MDS.BoxLimit
