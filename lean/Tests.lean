import MDS

namespace Tests
open MDS MDS.Signs Lean.Grind

def pair (same : Bool) (s : List Bool) : Rat :=
  amp [false, true] (fun i => [i && !same, !i || same]) (fun _ => (1:Rat)) s

-- Two possible inner labels, unit amplitudes. Independent sign slots
-- produce an average square of 2. Reusing a sign or omitting both gives 4.
example : cube 2 (fun s => pair false s * pair false s) = (8:Rat) := by decide +kernel
example : cube 2 (fun s => pair true s * pair true s) = (16:Rat) := by decide +kernel
example : cube 2 (fun _ => (1+1:Rat) * (1+1:Rat)) = (16:Rat) := by decide +kernel

-- Three blocks, good weight 5/4 and defect weight 1/4.
-- At least two defects: 3*(5/4)*(1/4)^2 + (1/4)^3 = 1/4.
example : tailWeight (5/4:Rat) (1/4) 2 3 0 = (1/4:Rat) := by decide +kernel
example : tailWeight (5/4:Rat) (1/4) 4 3 0 = 0 := by decide +kernel

-- Dropping the local constraint loses uniqueness already at one port.
example : ¬ Sweep.Completes (h:=1) (A:=Bool) (fun _ _ => True) := by
  intro h
  obtain ⟨x,_,hx⟩ := h (fun _ => false)
  have e := (hx (fun _ => false) trivial).trans (hx (fun _ => true) trivial).symm
  have := congrFun e 0
  contradiction
end Tests

namespace Tests
open MDS.BoxLimit MDS.Sweep

def flipWire (p : Bool) : Wire Bool where
  fwd x := xor p x
  rev x := xor p x
  left x := by cases p <;> cases x <;> rfl
  right x := by cases p <;> cases x <;> rfl

def toy : Latin Unit (fun _ => Bool) where
  row _ := flipWire
  col _ := flipWire
  agree _ p x := by cases x <;> cases p <;> rfl

def zero : Unit → Bool := fun _ => false
def one : Unit → Bool := fun _ => true

def wires : Wiring Rat (Unit → Bool) Bool (Unit → Bool) :=
  toy.make [zero,one] (by
    simp only [List.nodup_cons,List.mem_singleton]
    have ne : zero ≠ one := fun e => Bool.false_ne_true (congrFun e ())
    simp [ne]) (by
    intro x
    by_cases h : x () = false
    · have e : x = zero := funext fun u => by cases u; exact h
      simp [e]
    · have e : x = one := funext fun u => by cases u; simp [one,h]
      simp [e]) (by simp) [⟨(),false⟩,⟨(),true⟩] (by
        rintro ⟨⟨⟩,b⟩; cases b <;> simp) [false,true]
    (fun i x => if x () = i then 1 else 0)
    (fun i x => if x () = i then 3 else 1)

-- No shift gives 18. Flipping the wire gives 2. The true average is 10.
example : wires.diag zero = 18 := by decide +kernel
example : wires.diag one = 2 := by decide +kernel
example : wires.diag zero + wires.diag one = wires.total := by decide +kernel
example : 2 * wires.diag zero ≠ wires.total := by decide +kernel
example : wires.normSq one [false,true] = 2 := by decide +kernel

-- A scalar error estimate alone cannot justify the upstream comparison.
-- This intentionally does not assert BoundsAt or realization by a network.
def fake (k : Nat) : Stage Rat k where
  cs := []
  sites := 1
  pos := by decide
  common := by simp
  moved := ((1 * side k * side k : Nat) : Rat)
  cost := 0
  err := 0
  boundaryBits := 0
  cutoff := 0

theorem exactFake : Tiny fake := by
  intro m
  exact ⟨0,fun k _ => by simp [fake]; decide +kernel⟩

example : ¬ Transfer fake := by
  intro law
  obtain ⟨k,h⟩ := law exactFake (1/2) (by decide +kernel)
  have le := h k (Nat.le_refl k)
  change ((fake k).N:Rat) ≤ 0 + ((fake k).N:Rat) * (1/2) at le
  have hp : 0 < ((fake k).N:Rat) := (fake k).normPos
  have e : (1/2:Rat) + 1/2 = 1 := by decide +kernel
  grind
end Tests

-- Two locations, three copies each. Counting subsets would give 64.
example : (MDS.BoxLimit.tables 3 2).length = 16 := by decide +kernel
example : (MDS.BoxLimit.tables 3 2).length < 2^(3*2) := by decide +kernel
example : (MDS.BoxLimit.tables 1 0).length = 1 := by decide +kernel
