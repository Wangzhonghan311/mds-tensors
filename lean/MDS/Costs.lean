import MDS.Surface
import MDS.Precision
namespace MDS.BoxLimit
open Lean.Grind Std MDS.Geometry
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- The entries of a table are counts, not subsets of the copies. -/
def tables (t : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range (t+1)).flatMap fun a => (tables t n).map (List.cons a)

theorem tableCount (t n : Nat) : (tables t n).length = (t+1)^n := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    rw [tables,flatLen _ _ ((t+1)^n) (by intro a; simp [ih]),List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem member (t : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ t) :
    xs ∈ tables t xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons a l ih =>
    rw [List.length_cons,tables]
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le (h a (by simp))),
      List.mem_map.mpr ⟨l,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),rfl⟩⟩

/-- Local spectral estimate before scaling. Each block pays a choice
    bit, plus the charge for a good block or a defect, plus the probe. -/
def Local (t : Nat) (good bad c : R) (z : Nat × R) : Prop :=
  z.1 ≤ t ∧ z.2 ≤ ((t:R)-(z.1:R))*good + (z.1:R)*bad + (t:R)*c

theorem rowTotal {t : Nat} {good bad c : R} (row : List (Nat × R))
    (h : ∀ z ∈ row, Local t good bad c z) :
    let V : R := (row.length:R)*(t:R)
    let j : R := ((row.map Prod.fst).sum:Nat)
    (row.map Prod.snd).sum ≤ (V-j)*good + j*bad + V*c := by
  induction row with
  | nil => simp only [List.length_nil,List.map_nil,List.sum_nil,Semiring.natCast_zero]; grind
  | cons a l ih =>
    have first := (h a (by simp)).2
    have rest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Semiring.natCast_succ,
      Semiring.natCast_add] at *
    grind

/-- The remaining spectral input is a local bound and the rule for
    contracting, moving and adding a family with a common bound. -/
structure Assembly (lg : R → R) (n t : Nat) (r N cost a full c probe ρ tree l : R) where
  rows : List (List (Nat × R))
  nonempty : rows ≠ []
  nd : (rows.map fun row => row.map Prod.fst).Nodup
  len : ∀ row ∈ rows, row.length = n
  cell : ∀ row ∈ rows, ∀ z ∈ row, Local t (a+ρ+probe) (full+probe) c z
  keep : ∀ row ∈ rows, (((row.map Prod.fst).sum:Nat):R) ≤ l*((n:R)*(t:R))
  combine : ∀ u : R, (∀ row ∈ rows, (row.map Prod.snd).sum ≤ u) →
    r*cost ≤ u + r*(N*ρ + tree*lg (rows.length:R))

namespace Assembly
variable {lg : R → R} {n t : Nat} {r N cost a full c probe ρ tree l : R}
    (m : Assembly lg n t r N cost a full c probe ρ tree l)

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem count : m.rows.length ≤ (t+1)^n := by
  rw [← tableCount]
  have sub : (m.rows.map fun row => row.map Prod.fst) ⊆ tables t n := by
    intro x hx
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
    have e : (row.map Prod.fst).length = n := by rw [List.length_map,m.len row hr]
    rw [← e]
    apply member
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (m.cell row hr z hz).1
  simpa using m.nd.length_le_of_subset sub

theorem width (g : LogLaw lg) : lg (m.rows.length:R) ≤ (n:R) * lg ((t:R)+1) := by
  have pos := castMono (R:=R) (show 1 ≤ m.rows.length from List.length_pos_iff.mpr m.nonempty)
  rw [Semiring.natCast_one] at pos
  have e := castMono (R:=R) m.count
  rw [Semiring.natCast_pow,Semiring.natCast_succ] at e
  have h := g.mono (show 0 < (m.rows.length:R) by grind) e
  have hn := natNonneg (R:=R) t
  rw [logPow g (show 1 ≤ (t:R)+1 by grind)] at h
  exact h

include m in
theorem bound (g : LogLaw lg) {loss : R} (ha : 0 ≤ a) (hp : 0 ≤ full)
    (hr : 0 ≤ ρ) (ht : 0 ≤ tree) (hs : 0 ≤ r) (hl : l*full ≤ loss) :
    r*cost ≤ (n:R)*(t:R)*(a+ρ+probe+loss+c) +
      r*(N*ρ + tree*(n:R)*lg ((t:R)+1)) := by
  have hv := natNonneg (R:=R) (n*t)
  rw [Semiring.natCast_mul] at hv
  have core (row) (h : row ∈ m.rows) :
      (row.map Prod.snd).sum ≤ (n:R)*(t:R)*(a+ρ+probe+loss+c) := by
    have base := rowTotal row (m.cell row h)
    dsimp only at base
    rw [m.len row h] at base
    have d := natNonneg (R:=R) (row.map Prod.fst).sum
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ a+ρ by grind) d
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left (m.keep row h) hp
    have a3 := OrderedRing.mul_le_mul_of_nonneg_left hl hv
    grind
  have b := m.combine _ core
  have u := OrderedRing.mul_le_mul_of_nonneg_left (m.width g) ht
  have v := OrderedRing.mul_le_mul_of_nonneg_left u hs
  grind
end Assembly
end MDS.BoxLimit
