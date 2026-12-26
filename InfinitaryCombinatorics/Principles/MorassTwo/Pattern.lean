import InfinitaryCombinatorics.Principles.MorassTwo.Arrows

/-! # Two properties of the lower diagram in the gap-two construction

Marking and rigid steps concern the lower diagram only. In a rigid
step the moving map cannot fix even one source point. The quantifier
on limits includes the last level of a segment.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable (M : MorassDiagram X Y)

/-- The only arrow with a fixed source point fixes its entire source. -/
def RigidStep (i j : X) : Prop :=
  LastBefore i j ∧ ∀ a : Arrow M, a.src = i → a.dst = j →
    ∀ x ∈ M.L a.src, a.fn x = x → EqOn a.fn id (M.L a.src)

/-- Above any bound every point has a critical descendant. -/
def CofinalMarking (t : X) : Prop :=
  ∀ p : Point M, p.level < t → ∀ b < t, ∃ q : Point M, q.level < t ∧
    b < q.level ∧ q.IsSplit ∧ ∃ a : Arrow M, a.Takes p q

/-- Before every nonzero limit, rigid steps are cofinal. -/
def CofinalResets (t : X) : Prop :=
  ∀ j ≤ t, (¬ ∃ i, LastBefore i j) → ∀ i < j,
    ∃ k < j, i < k ∧ ∃ r < j, RigidStep M k r

structure Prepared (t : X) : Prop where
  marks : CofinalMarking M t
  resets : CofinalResets M t

/-- All maps into a proper limit have strictly bounded image there. -/
def Short (t : X) : Prop :=
  ∀ a : Arrow M, a.dst < t → (¬ ∃ i, LastBefore i a.dst) →
    ∃ y ∈ M.L a.dst, ∀ x ∈ M.L a.src, a.fn x < y

variable {M} {i j t : X}

/-- No nonidentity branch of a rigid step can fix a label. -/
theorem RigidStep.moves (r : RigidStep M i j) (a : Arrow M) (s : a.src = i)
    (d : a.dst = j) (m : ¬ EqOn a.fn id (M.L a.src)) {x} (l : x ∈ M.L a.src) :
    a.fn x ≠ x :=
  fun h => m (r.2 a s d x l h)

/-- One piece of the lower tree can only witness two requests
at the same source level if the requested points coincide. -/
theorem markers_separate [WellFoundedLT X] {p p' q : Point M} (same : p.level = p'.level)
    {a b : Arrow M} (ap : a.Takes p q) (bp : b.Takes p' q) :
    p = p' := by
  obtain ⟨f,hf,fa⟩ := a.rep
  obtain ⟨g,hg,gb⟩ := b.rep
  have eq : f p.val = g p'.val := by
    rw [← fa (ap.1 ▸ p.mem),← gb (bp.1 ▸ p'.mem),ap.2.2,bp.2.2]
  rw [← ap.1,← ap.2.1] at hf
  rw [← bp.1,← bp.2.1,← same] at hg
  have lt : p.level < q.level := by rw [ap.1,ap.2.1]; exact a.lt
  exact Point.ext same (M.unique lt hf hg p.mem (same.symm ▸ p'.mem) eq)

end InfinitaryCombinatorics.MorassTwo
