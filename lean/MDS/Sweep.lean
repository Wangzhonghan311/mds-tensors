import Std

/-!
Section 2, lattice-box sweep.  Only support constraints enter here.
At each vertex the first row is its incoming half, the second its outgoing half.
The incoming half is the high half at a block and the low half at a check.
-/
namespace MDS.Sweep

def Unique {X : Type} (P : X → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-- A system of local relations with arbitrary dependencies at earlier stages. -/
theorem dag {V X : Type} (stage : V → Nat)
    (rule : (v : V) → ((w : V) → stage w < stage v → X) → X → Prop)
    (loc : ∀ v prev, Unique (rule v prev)) :
    Unique (fun f : V → X => ∀ v, rule v (fun w _ => f w) (f v)) := by
  let step := fun v prev => Classical.choose (loc v prev)
  have spec (v) (prev) : rule v prev (step v prev) ∧
      ∀ y, rule v prev y → y = step v prev :=
    Classical.choose_spec (loc v prev)
  have wf : WellFounded (fun w v => stage w < stage v) := (measure stage).wf
  let f := wf.fix (C := fun _ => X) step
  have eqn (v : V) : f v = step v (fun w _ => f w) := WellFounded.fix_eq _ _ _
  refine ⟨f, ?_, ?_⟩
  · intro v
    exact (eqn v).symm ▸ (spec v (fun w _ => f w)).1
  · intro g hg
    funext v
    induction v using wf.induction with
    | h v ih =>
      have same : (fun w (_ : stage w < stage v) => g w) =
                  (fun w (_ : stage w < stage v) => f w) := funext fun w => funext (ih w)
      have valid := hg v
      rw [same] at valid
      exact ((spec v _).2 _ valid).trans (eqn v).symm

/-- The two lists of slots may occupy some of the axes in a larger ambient grid. -/
structure Split (s h : Nat) where
  hi : Fin h → Fin s
  lo : Fin h → Fin s
  sep : ∀ i j, hi i ≠ lo j

/-- Any strict top/bottom partition suffices. No sorting within either half is needed. -/
def byProjection {s h : Nat} {P : Type} [LT P] [Std.Irrefl (α := P) (· < ·)]
    (p : Fin s → P) (hi lo : Fin h → Fin s)
    (top : ∀ i j, p (lo j) < p (hi i)) : Split s h :=
  ⟨hi, lo, fun i j e => Std.Irrefl.irrefl (r := (· < ·)) (p (lo j)) (e ▸ top i j)⟩

abbrev Point (s : Nat) := Fin s → Nat
abbrev Box (s R : Nat) := {o : Point s // ∀ k, o k < R}

variable {s h R : Nat}

def shift (p : Point s) (k : Fin s) : Point s :=
  fun a => p a + if a = k then 1 else 0

theorem shift_cancel {p q : Point s} {k : Fin s} (e : shift p k = shift q k) :
    p = q := by
  funext a
  exact Nat.add_right_cancel (congrFun e a)

def mass (p : Point s) (axes : List (Fin s)) : Nat := (axes.map p).sum

theorem mass_shift (p : Point s) (k : Fin s) (axes : List (Fin s)) :
    mass p axes ≤ mass (shift p k) axes ∧
    (k ∈ axes → mass p axes < mass (shift p k) axes) ∧
    (k ∉ axes → mass p axes = mass (shift p k) axes) := by
  induction axes with
  | nil => simp [mass]
  | cons a xs ih =>
    have base : mass p (a :: xs) = p a + mass p xs := by simp [mass]
    have next : mass (shift p k) (a :: xs) =
        (p a + if a = k then 1 else 0) + mass (shift p k) xs := by
      simp [mass, shift]
    rw [base, next]
    rcases ih with ⟨hle, hlt, heq⟩
    by_cases e : a = k
    · subst a
      simp only [↓reduceIte, List.mem_cons, true_or, not_true_eq_false,
        true_implies, false_implies, and_true]
      omega
    · simp only [e, ↓reduceIte, Nat.add_zero, List.mem_cons, Ne.symm e, false_or]
      exact ⟨Nat.add_le_add_left hle _, fun hk => Nat.add_lt_add_left (hlt hk) _,
        fun hk => congrArg _ (heq hk)⟩

namespace Split
variable (d : Split s h)

/-- Exactly the check sites incident to at least one actual block slot. -/
abbrev Check (R : Nat) := {y : Point s // ∃ (o : Box s R) (i : Fin h),
    shift o.val (d.hi i) = y ∨ shift o.val (d.lo i) = y}

abbrev Node (R : Nat) := Sum (Box s R) (d.Check R)

def high (o : Box s R) (i : Fin h) : d.Check R :=
  ⟨shift o.val (d.hi i), o, i, .inl rfl⟩

def low (o : Box s R) (i : Fin h) : d.Check R :=
  ⟨shift o.val (d.lo i), o, i, .inr rfl⟩

theorem low_cancel {o u : Box s R} {i : Fin h} (e : d.low o i = d.low u i) : o = u :=
  Subtype.ext (shift_cancel (k := d.lo i) (congrArg Subtype.val e))

def lows : List (Fin s) := (List.finRange h).map d.lo

/-- Discretize the original chamber by giving low slots weight 1, high slots 0.
Checks precede blocks of the same mass. -/
def stage : d.Node R → Nat
  | .inl o => 2 * mass o.val d.lows + 1
  | .inr y => 2 * mass y.val d.lows

theorem high_before (o : Box s R) (i : Fin h) :
    d.stage (.inr (d.high o i)) < d.stage (.inl o) := by
  have absent : d.hi i ∉ d.lows := by
    intro hx
    obtain ⟨j, _, ej⟩ := List.mem_map.mp hx
    exact d.sep i j ej.symm
  have same := (mass_shift o.val (d.hi i) d.lows).2.2 absent
  change 2 * mass (shift o.val (d.hi i)) d.lows < 2 * mass o.val d.lows + 1
  omega

theorem low_after (o : Box s R) (j : Fin h) :
    d.stage (.inl o) < d.stage (.inr (d.low o j)) := by
  have present : d.lo j ∈ d.lows := List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩
  have more := (mass_shift o.val (d.lo j) d.lows).2.1 present
  change 2 * mass o.val d.lows + 1 < 2 * mass (shift o.val (d.lo j)) d.lows
  omega

end Split

/-- Internal wires are labelled on the check side. The forward permutation
gives the corresponding label on the block side, for either orientation. -/
structure Wire (A : Type) where
  fwd : A → A
  rev : A → A
  right : ∀ a, fwd (rev a) = a
  left : ∀ a, rev (fwd a) = a

abbrev Row (h : Nat) (A : Type) := Fin h → A
abbrev Word (h : Nat) (A : Type) := Row h A × Row h A
abbrev Code (h : Nat) (A : Type) := Row h A → Row h A → Prop
def Completes {A : Type} (C : Code h A) : Prop := ∀ x, Unique (C x)

theorem local_word {A : Type} (C : Code h A) (dec : Completes C)
    (readSlot : Fin h → A → Prop) (det : ∀ i, Unique (readSlot i)) :
    Unique (fun w : Word h A => C w.1 w.2 ∧ ∀ i, readSlot i (w.1 i)) := by
  let x := fun i => Classical.choose (det i)
  have spec (i) : readSlot i (x i) ∧ ∀ a, readSlot i a → a = x i :=
    Classical.choose_spec (det i)
  obtain ⟨y, good, only⟩ := dec x
  refine ⟨(x, y), ⟨good, fun i => (spec i).1⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨ok, inputs⟩
  have e : u = x := funext fun i => (spec i).2 _ (inputs i)
  subst u
  exact Prod.ext rfl (only v ok)

namespace Split
variable (d : Split s h) {A : Type}

abbrev Flow (R : Nat) (A : Type) := d.Node R → Word h A
abbrev Incoming (R : Nat) (A : Type) :=
  (y : d.Check R) → (j : Fin h) → (¬ ∃ o, d.low o j = y) → A
abbrev Outgoing (R : Nat) (A : Type) :=
  (y : d.Check R) → (i : Fin h) → (¬ ∃ o, d.high o i = y) → A

def output (F : d.Flow R A) : d.Outgoing R A :=
  fun y i _ => (F (.inr y)).2 i

/-- Physical constraints, independent of sweep order. At a check the rows
are in low/high order, at a block they are in high/low order. -/
def Valid (C D : Code h A) (H L : Box s R → Fin h → Wire A)
    (b : d.Incoming R A) (F : d.Flow R A) : Prop :=
  (∀ o, C (F (.inl o)).1 (F (.inl o)).2) ∧
  (∀ y, D (F (.inr y)).1 (F (.inr y)).2) ∧
  (∀ o i, (F (.inl o)).1 i = (H o i).fwd ((F (.inr (d.high o i))).2 i)) ∧
  (∀ o j, (F (.inl o)).2 j = (L o j).fwd ((F (.inr (d.low o j))).1 j)) ∧
  (∀ y j miss, (F (.inr y)).1 j = b y j miss)

def Feed (H L : Box s R → Fin h → Wire A) (b : d.Incoming R A) :
    (v : d.Node R) → ((w : d.Node R) → d.stage w < d.stage v → Word h A) →
    Fin h → A → Prop
  | .inl o, prev, i, a =>
      a = (H o i).fwd ((prev (.inr (d.high o i)) (d.high_before o i)).2 i)
  | .inr y, prev, j, a =>
      (∀ (o : Box s R) (e : d.low o j = y),
         (prev (.inl o) (e ▸ d.low_after o j)).2 j = (L o j).fwd a) ∧
      (∀ miss, a = b y j miss)

theorem feed_unique (H L : Box s R → Fin h → Wire A) (b : d.Incoming R A)
    (v : d.Node R) (prev : (w : d.Node R) → d.stage w < d.stage v → Word h A)
    (i : Fin h) : Unique (d.Feed H L b v prev i) := by
  cases v with
  | inl o =>
    exact ⟨_, rfl, fun _ e => e⟩
  | inr y =>
    simp only [Unique, Feed]
    by_cases ex : ∃ o, d.low o i = y
    · obtain ⟨o, rfl⟩ := ex
      let z := (prev (.inl o) (d.low_after o i)).2 i
      refine ⟨(L o i).rev z, ⟨?_, ?_⟩, ?_⟩
      · intro u e
        have eu : u = o := d.low_cancel e
        subst u
        exact ((L o i).right z).symm
      · exact fun miss => False.elim (miss ⟨o, rfl⟩)
      · intro a ha
        exact ((L o i).left a).symm.trans (congrArg (L o i).rev (ha.1 o rfl).symm)
    · exact ⟨b y i ex, ⟨fun o e => False.elim (ex ⟨o, e⟩), fun _ => rfl⟩,
        fun _ ha => ha.2 ex⟩

/-- All block and check words, including all internal labels and all exposed
outputs, exist and are unique for each choice of exposed inputs. -/
theorem sweep (C D : Code h A) (c : Completes C) (dc : Completes D)
    (H L : Box s R → Fin h → Wire A) (b : d.Incoming R A) :
    Unique (d.Valid C D H L b) := by
  let code : d.Node R → Code h A := Sum.elim (fun _ => C) (fun _ => D)
  have comp (v : d.Node R) : Completes (code v) := by
    cases v with
    | inl => exact c
    | inr => exact dc
  let rule := fun v prev (w : Word h A) =>
    code v w.1 w.2 ∧ ∀ i, d.Feed H L b v prev i (w.1 i)
  have equiv (F : d.Flow R A) :
      d.Valid C D H L b F ↔ ∀ v, rule v (fun w _ => F w) (F v) := by
    constructor
    · rintro ⟨cb, cd, highEdge, lowEdge, bound⟩ v
      cases v with
      | inl o => exact ⟨cb o, highEdge o⟩
      | inr y =>
        refine ⟨cd y, fun j => ⟨?_, bound y j⟩⟩
        intro o e
        subst y
        exact lowEdge o j
    · intro all
      exact ⟨fun o => (all (.inl o)).1, fun y => (all (.inr y)).1,
        fun o i => (all (.inl o)).2 i,
        fun o j => ((all (.inr (d.low o j))).2 j).1 o rfl,
        fun y j => ((all (.inr y)).2 j).2⟩
  obtain ⟨F, valid, unique⟩ := dag d.stage rule (fun v prev =>
    local_word _ (comp v) _ (d.feed_unique H L b v prev))
  exact ⟨F, (equiv F).mpr valid, fun G hg => unique G ((equiv G).mp hg)⟩

end Split
/-- A relabelling of all 2h slots, with the left copy of Fin h read first. -/
structure Order (h : Nat) where
  slot : (Fin h ⊕ Fin h) → Fin (h + h)
  pos : Fin (h + h) → (Fin h ⊕ Fin h)
  to_slot : ∀ k, slot (pos k) = k
  to_pos : ∀ t, pos (slot t) = t

namespace Order
variable (a : Order h)

def swap : Order h where
  slot := fun t => a.slot (Sum.swap t)
  pos := fun k => Sum.swap (a.pos k)
  to_slot := by intro k; simp [a.to_slot]
  to_pos := by intro t; simp [a.to_pos]

def pack {A : Type} (x y : Row h A) : Fin (h + h) → A :=
  fun k => Sum.elim x y (a.pos k)

theorem at_in {A : Type} (x y : Row h A) (i : Fin h) :
    a.pack x y (a.slot (.inl i)) = x i := by simp [pack, a.to_pos]

theorem at_out {A : Type} (x y : Row h A) (i : Fin h) :
    a.pack x y (a.slot (.inr i)) = y i := by simp [pack, a.to_pos]

theorem unpack {A : Type} (z : Fin (h + h) → A) :
    a.pack (fun i => z (a.slot (.inl i))) (fun j => z (a.slot (.inr j))) = z := by
  funext k
  unfold pack
  have e := a.to_slot k
  cases hk : a.pos k with
  | inl i => rw [hk] at e; exact congrArg z e
  | inr j => rw [hk] at e; exact congrArg z e

/-- The same port ordering acts on a check and the adjacent block with opposite
orientations. -/
theorem swap_pack {A : Type} (x y : Row h A) :
    a.swap.pack y x = a.pack x y := by
  funext k
  simp only [pack, swap]
  cases a.pos k <;> rfl

def arranged {A : Type} (K : (Fin (h + h) → A) → Prop) : Code h A :=
  fun x y => K (a.pack x y)

end Order

/-- Every half of the coordinates has unique completion in K. -/
def HalfMDS {A : Type} (K : (Fin (h + h) → A) → Prop) : Prop :=
  ∀ a : Order h, Completes (a.arranged K)

/-- Independent copies packed into a single symbol at each port. -/
def Bundled {A : Type} (B : Type) (K : (Fin (h + h) → A) → Prop)
    (w : Fin (h + h) → B → A) : Prop := ∀ b, K (fun k => w k b)

theorem bundle_mds {A : Type} (B : Type) (K : (Fin (h + h) → A) → Prop)
    (c : HalfMDS K) : HalfMDS (Bundled B K) := by
  intro a x
  let slice := fun (x : Row h (B → A)) b i => x i b
  have eqn (y : Row h (B → A)) (b : B) :
      (fun k => a.pack x y k b) = a.pack (slice x b) (slice y b) := by
    funext k
    unfold Order.pack
    cases a.pos k <;> rfl
  let y : Row h (B → A) := fun j b => Classical.choose (c a (slice x b)) j
  refine ⟨y, ?_, ?_⟩
  · intro b
    rw [eqn]
    exact (Classical.choose_spec (c a (slice x b))).1
  · intro other good
    funext i b
    have ok := good b
    rw [eqn] at ok
    exact congrFun ((Classical.choose_spec (c a (slice x b))).2 (slice other b) ok) i

/-- Two-port repetition probes are covered over any alphabet. -/
def Repetition {A : Type} (w : Fin (1 + 1) → A) : Prop := ∀ i j, w i = w j

theorem repetition_mds (A : Type) : HalfMDS (h := 1) (@Repetition A) := by
  intro a x
  refine ⟨fun _ => x 0, ?_, ?_⟩
  · have all (k) : a.pack x (fun _ => x 0) k = x 0 := by
      unfold Order.pack
      cases a.pos k with
      | inl i => exact congrArg x (show i = 0 by omega)
      | inr => rfl
    exact fun i j => (all i).trans (all j).symm
  · intro y good
    funext i
    have e := good (a.slot (.inr i)) (a.slot (.inl 0))
    rw [a.at_out, a.at_in] at e
    exact e

namespace Split
variable (d : Split s h) {A : Type}

/-- Support of the boundary relation obtained by forgetting the internal labels. -/
def Supports (C D : Code h A) (H L : Box s R → Fin h → Wire A)
    (b : d.Incoming R A) (out : d.Outgoing R A) : Prop :=
  ∃ F, d.Valid C D H L b F ∧ d.output F = out

theorem boundary (C D : Code h A) (c : Completes C) (dc : Completes D)
    (H L : Box s R → Fin h → Wire A) (b : d.Incoming R A) :
    Unique (d.Valid C D H L b) ∧ Unique (d.Supports C D H L b) := by
  have whole := d.sweep C D c dc H L b
  refine ⟨whole, ?_⟩
  obtain ⟨F, valid, only⟩ := whole
  refine ⟨d.output F, ⟨F, valid, rfl⟩, ?_⟩
  rintro out ⟨G, ok, rfl⟩
  exact congrArg d.output (only _ ok)

end Split

/-- A direction may induce any ordering satisfying the indicated strict gap.
The grid can have unused axes and the alphabet can consist of bundled symbols.
No hypothesis of an acyclic wiring or of a global solution is required. -/
theorem projected {P A : Type} [LT P] [Std.Irrefl (α := P) (· < ·)]
    (p : Fin s → P) (axis : Fin (h + h) → Fin s) (a : Order h)
    (top : ∀ i j, p (axis (a.slot (.inr j))) < p (axis (a.slot (.inl i))))
    (K D : (Fin (h + h) → A) → Prop) (c : HalfMDS K) (dc : HalfMDS D)
    (H L : Box s R → Fin h → Wire A) :
    let d := byProjection p (fun i => axis (a.slot (.inl i)))
      (fun j => axis (a.slot (.inr j))) top
    ∀ b : d.Incoming R A,
      Unique (d.Valid (a.arranged K) (a.swap.arranged D) H L b) ∧
      Unique (d.Supports (a.arranged K) (a.swap.arranged D) H L b) := by
  intro d b
  exact d.boundary _ _ (c a) (dc a.swap) H L b

/-- Independent components may have different sizes, alphabets and boundary
types. This also applies to the parallel copies of a box. -/
theorem parallel {I : Type} {X : I → Type} (P : (i : I) → X i → Prop)
    (single : ∀ i, Unique (P i)) :
    Unique (fun f : (i : I) → X i => ∀ i, P i (f i)) := by
  refine ⟨fun i => Classical.choose (single i),
    fun i => (Classical.choose_spec (single i)).1, ?_⟩
  exact fun g good => funext fun i => (Classical.choose_spec (single i)).2 _ (good i)

end MDS.Sweep

#check MDS.Sweep.Split.sweep
#check MDS.Sweep.projected
#print axioms MDS.Sweep.dag
#print axioms MDS.Sweep.Split.sweep
#print axioms MDS.Sweep.projected
#print axioms MDS.Sweep.bundle_mds
#print axioms MDS.Sweep.repetition_mds
#print axioms MDS.Sweep.parallel
