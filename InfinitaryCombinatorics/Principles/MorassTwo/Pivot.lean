import InfinitaryCombinatorics.Principles.MorassTwo.Direct

/-! # The first moved level of an upper embedding

One lower arrow implements the action on every point of that row.
The first moved level can be the source endpoint. That case
characterizes the left branches among the given embeddings.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b x : X}

namespace Embedding
variable {f : Embedding M a b} {e : Arrow M}

structure FixesThrough (f : Embedding M a b) (x : X) : Prop where
  level : ∀ z ≤ x, f.level z = z
  point : ∀ p : Point M, p.level ≤ x → f.point p = p
  arrow : ∀ t : Arrow M, t.dst ≤ x → f.arrow t = t

structure Pivot (f : Embedding M a b) (e : Arrow M) : Prop where
  source : e.src ≤ a
  target : e.dst = f.level e.src
  fixed : f.FixedBelow e.src
  first : ∀ p : Point M, p.level = e.src → e.Takes p (f.point p)

/-- The quantifier for uniqueness ranges over all candidate arrows. -/
def HasPivot (f : Embedding M a b) : Prop :=
  ∃ e, f.Pivot e ∧ a ≤ e.dst ∧ ∀ d, f.Pivot d → e = d

theorem Pivot.left (p : f.Pivot e) (h : e.src = a) :
    f = Embedding.left e h (p.target.trans ((congrArg f.level h).trans f.top)) :=
  eq_left (h ▸ p.fixed) _ _ _ (fun t l => p.first t (l.trans h.symm))

theorem Pivot.before (p : f.Pivot e) (high : a ≤ e.dst) (xa : x < a) :
    f.level x < a ↔ x < e.src := by
  constructor
  · intro h
    by_contra! le
    have q := high.trans_eq p.target
    rcases le.eq_or_lt with rfl|l
    · exact h.not_ge q
    exact h.not_ge (q.trans (f.strict p.source xa.le l).le)
  intro l
  exact (p.fixed.level _ l).symm ▸ xa

theorem HasPivot.rigid (p : f.HasPivot) (xa : x < a) (l : f.level x < a) :
    f.FixesThrough x := by
  obtain ⟨_,q,w,_⟩ := p
  have lt := (q.before w xa).mp l
  exact ⟨fun _ m => q.fixed.level _ (lt_of_le_of_lt m lt),
    fun _ m => q.fixed.point _ (lt_of_le_of_lt m lt),
    fun _ m => q.fixed.arrow _ (lt_of_le_of_lt m lt)⟩

end Embedding

namespace Stages
variable (S : Stages M A)

def Pivots : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ f ∈ S.F i j, f.HasPivot

def OldLevels : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ f ∈ S.F i j, ∀ x < S.θ i, f.level x < S.θ i → f.FixesThrough x

theorem Pivots.old_levels (p : S.Pivots) : S.OldLevels :=
  fun _ _ ij f l _ => (p ij f l).rigid

end Stages
end InfinitaryCombinatorics.MorassTwo
