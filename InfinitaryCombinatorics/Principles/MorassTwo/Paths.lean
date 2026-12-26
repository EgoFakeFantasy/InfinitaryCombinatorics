import InfinitaryCombinatorics.Principles.Morass

/-! # Paths and their relative position in a lower diagram

A strict comparison is witnessed at one level by two distinct
points. At every later level a *single* arrow carries both points
to the corresponding values. No well-foundedness of the two linear
orders is part of this definition.
-/

namespace InfinitaryCombinatorics.MorassDiagram
open Set
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y}

@[ext]
structure Path (M : MorassDiagram X Y) where
  val : X → Y
  mem : ∀ i, val i ∈ M.L i
  edge : ∀ ⦃i j⦄, i < j → M.Edge i (val i) j (val j)

namespace Path
variable {p q : M.Path} {i j : X}

def Ray (p q : M.Path) (i : X) : Prop :=
  p.val i < q.val i ∧
    ∀ j, i < j → ∃ f ∈ M.F i j, f (p.val i) = p.val j ∧ f (q.val i) = q.val j

def Below (p q : M.Path) : Prop := ∃ i, p.Ray q i

theorem Ray.lt_of_le (h : p.Ray q i) (l : i ≤ j) : p.val j < q.val j := by
  rcases l.eq_or_lt with rfl|ij
  · exact h.1
  obtain ⟨f,m,e,t⟩ := h.2 _ ij
  exact e ▸ t ▸ M.strict m (p.mem i) (q.mem i) h.1

theorem Below.asymm (h : p.Below q) : ¬ q.Below p := by
  obtain ⟨i,a⟩ := h
  rintro ⟨j,b⟩
  exact (a.lt_of_le (le_max_left i j)).not_gt (b.lt_of_le (le_max_right i j))

end Path

def PathChain (M : MorassDiagram X Y) (Q : Set M.Path) : Prop :=
  Q.Nonempty ∧ ∀ p ∈ Q, ∀ q ∈ Q, p = q ∨ p.Below q ∨ q.Below p

end InfinitaryCombinatorics.MorassDiagram
