import InfinitaryCombinatorics.Principles.MorassTwo.Projection

/-! # Reading the level projection on a possibly ill-founded axis

A table only determines the values on each source row. For a
well-ordered lower axis the usual projection and the table below
give exactly the same restricted maps.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo.Stages
open Set Cardinal
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} (S : Stages M A)

/-- The first upper width, if there is a first stage, is one. -/
def Rooted : Prop :=
  ∀ i, (∀ j, ¬ j < i) → ∃ x, Iio (S.θ i) = {x}

/-- The ordinary diagram contains all representatives of precisely
the level restrictions coming from the upper family. -/
structure IsProjection (V : MorassDiagram A X) : Prop where
  rows : ∀ i, V.L i = Iio (S.θ i)
  maps : ∀ i j g, g ∈ V.F i j ↔
    i < j ∧ ∃ f ∈ S.F i j, EqOn g f.level (Iio (S.θ i))

namespace IsProjection
variable {S} {V : MorassDiagram A X} (r : S.IsProjection V)
include r

theorem small (i j : A) : #(V.restrictions i j) ≤ #(S.F i j) := by
  let eval := fun f : S.F i j => fun x : V.L i => f.val.level x.val
  have sub : V.restrictions i j ⊆ range eval := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨_,f,hf,q⟩ := (r.maps _ _ _).mp hg
    exact ⟨⟨f,hf⟩,funext fun x => (q (r.rows i ▸ x.property)).symm⟩
  exact (mk_le_mk_of_subset sub).trans mk_range_le

theorem family_iff [WellFoundedLT X] (ne : ∀ i, (M.L (S.θ i)).Nonempty)
    (i j : A) (g : X → X) :
    g ∈ V.F i j ↔ ∃ h ∈ (S.projection ne).F i j, EqOn g h (V.L i) := by
  rw [r.maps,r.rows]
  constructor
  · rintro ⟨ij,f,p,e⟩
    exact ⟨f.level,⟨ij,f,p,rfl⟩,e⟩
  rintro ⟨_,⟨ij,f,p,rfl⟩,e⟩
  exact ⟨ij,f,p,e⟩

end IsProjection
end InfinitaryCombinatorics.MorassTwo.Stages
