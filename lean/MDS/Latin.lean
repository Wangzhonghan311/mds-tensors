import MDS.Average
namespace MDS.BoxLimit
open MDS.Sweep
variable {E : Type} {X : E → Type}

/-- Per-edge Latin translations. For example, a field element is
    added on each code wire and a bit is XORed on each probe wire. -/
structure Latin (E : Type) (X : E → Type) where
  row : ∀ e, X e → Wire (X e)
  col : ∀ e, X e → Wire (X e)
  agree : ∀ e p x, (row e p).fwd x = (col e x).fwd p

namespace Latin
variable (u : Latin E X)
abbrev Word (X : E → Type) := ∀ e, X e
def shift (p x : Word X) : Word X := fun e => (u.row e (p e)).fwd (x e)

theorem reorder (xs : List (Word X)) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (x : Word X) :
    (xs.map fun p => u.shift p x).Perm xs := by
  let back := fun y : Word X => fun e => (u.col e (x e)).rev (y e)
  have left (p) : back (u.shift p x) = p := by
    funext e
    simp [back,shift,u.agree,Wire.left]
  have right (y) : u.shift (back y) x = y := by
    funext e
    simp [back,shift,u.agree,Wire.right]
  have nd' : (xs.map fun p => u.shift p x).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply nd.imp
    intro p q neq eq
    exact neq ((left p).symm.trans ((congrArg back eq).trans (left q)))
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro y
  exact ⟨fun _ => full y,fun _ => List.mem_map.mpr ⟨back y,full _,right y⟩⟩

variable [∀ e, DecidableEq (X e)]
def mask (slots : List (Sigma X)) (x : Word X) :=
  slots.map fun z => decide (x z.1 = z.2)

theorem inject (slots : List (Sigma X)) (all : ∀ z, z ∈ slots)
    (x y : Word X) (he : mask slots x = mask slots y) : x = y := by
  funext e
  unfold mask at he
  have a := List.map_inj_left.mp he ⟨e,x e⟩ (all _)
  simpa [eq_comm] using a

def make {B R : Type} (xs : List (Word X)) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (ne : xs ≠ []) (slots : List (Sigma X)) (all : ∀ z, z ∈ slots)
    (rows : List B) (check residual : B → Word X → R) :
    Wiring R (Word X) B (Word X) where
  xs := xs
  rows := rows
  choices := xs
  nonempty := ne
  distinct := nd
  n := slots.length
  mask := mask slots
  len := fun _ => by simp [mask]
  inj := inject slots all
  shift := u.shift
  perm := u.reorder xs nd full
  check := check
  residual := residual
end Latin
end MDS.BoxLimit
