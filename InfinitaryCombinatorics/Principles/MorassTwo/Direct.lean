import InfinitaryCombinatorics.Principles.MorassTwo.Stages

/-! # Continuous limits in the upper diagram

A prolongation retargets the endpoint. All point labels and all lower
arrow functions are unchanged, even on arrows ending at that endpoint.
The target level itself can change.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d : X}

namespace Embedding

structure Prolongs (g : Embedding M a c) (f : Embedding M a b) : Prop where
  level : ∀ i < a, f.level i = g.level i
  point : ∀ p : Point M, p.level ≤ a → (f.point p).val = (g.point p).val
  arrow : ∀ e : Arrow M, e.dst ≤ a → (f.arrow e).fn = (g.arrow e).fn

namespace Prolongs
variable {f : Embedding M a b} {g : Embedding M a c} {h : Embedding M a d}

theorem symm (u : g.Prolongs f) : f.Prolongs g :=
  ⟨fun i l => (u.level i l).symm,fun p l => (u.point p l).symm,fun e l => (u.arrow e l).symm⟩

theorem trans (u : g.Prolongs f) (v : h.Prolongs g) : h.Prolongs f :=
  ⟨fun i l => (u.level i l).trans (v.level i l),fun p l => (u.point p l).trans (v.point p l),
    fun e l => (u.arrow e l).trans (v.arrow e l)⟩

theorem eq {r : Embedding M a b} (u : r.Prolongs f) : f = r := by
  have level (i) (l : i ≤ a) : f.level i = r.level i := by
    rcases l.eq_or_lt with rfl|t
    · exact f.top.trans r.top.symm
    exact u.level i t
  refine Embedding.ext (fun i l => level i l) ?_ ?_
  · intro p l
    exact Point.ext ((f.point_level _ l).trans ((level _ l).trans (r.point_level _ l).symm))
      (u.point p l)
  intro e l
  exact Arrow.ext ((f.source _ l).trans ((level _ (e.lt.le.trans l)).trans (r.source _ l).symm))
    ((f.target _ l).trans ((level _ l).trans (r.target _ l).symm))
    (fun _ _ => congrFun (u.arrow e l) _)

end Prolongs
end Embedding

namespace Stages

/-- Every lower arrow between two endpoints has its left embedding. -/
def Spans (S : Stages M A) : Prop :=
  StrictMono S.θ ∧ ∀ ⦃i j⦄, i < j → ∀ e : Arrow M, ∀ s : e.src = S.θ i,
    ∀ t : e.dst = S.θ j, Embedding.left e s t ∈ S.F i j

/-- Exactly the earlier arrows, prolonged to a fixed last target. -/
def DirectAt (S : Stages M A) (k : A) : Prop :=
  (∀ ⦃i⦄, i < k → ∀ g ∈ S.F i k, ∃ j, i < j ∧ j < k ∧ ∃ f ∈ S.F i j, g.Prolongs f) ∧
  (∀ ⦃i j⦄, i < j → j < k → ∀ f ∈ S.F i j, ∃ g ∈ S.F i k, g.Prolongs f)

/-- At a direct target each earlier embedding has a unique prolongation. -/
theorem DirectAt.unique {S : Stages M A} {i j k : A} (h : S.DirectAt k)
    (ij : i < j) (jk : j < k) {f} (hf : f ∈ S.F i j) :
    ∃! g, g ∈ S.F i k ∧ g.Prolongs f := by
  obtain ⟨g,m,r⟩ := h.2 ij jk _ hf
  exact ⟨g,⟨m,r⟩,fun _ p => (p.2.symm.trans r).eq⟩

end Stages
end InfinitaryCombinatorics.MorassTwo
