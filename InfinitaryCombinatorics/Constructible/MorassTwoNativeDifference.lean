import InfinitaryCombinatorics.Constructible.MorassTwoDrawingInterpolation
import MorassTwoBranchLaw

/-! # First differences as a set of ordinal inputs

Two internal arrows represented on native ordinals disagree first
at exactly the indicated input. Both directions use the same graph
entries, including the empty case.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {f₀ e₀ : σ.ToType ↪o τ.ToType}

def firstDifferences (f₀ e₀ : σ.ToType ↪o τ.ToType) : Set σ.ToType :=
  {x | f₀ x ≠ e₀ x ∧ ∀ y < x, f₀ y = e₀ y}

theorem Represents.differs (ff : E.Represents f f₀) (ee : E.Represents e e₀)
    (x : σ.ToType) : DifferAt_d f e (E.point x) ↔ f₀ x ≠ e₀ x := by
  constructor
  · rintro ⟨_,_,a,b,ne⟩ h
    apply ne
    rw [ff.arrow.eq a (ff.2 x),ee.arrow.eq b (ee.2 x),h]
    rfl
  intro h
  exact ⟨_,_,ff.2 x,ee.2 x,fun eq => h (E.point_inj eq)⟩

theorem Represents.first_diff (ff : E.Represents f f₀) (ee : E.Represents e e₀)
    (x : σ.ToType) : FirstDifference_d f e (E.point x) ↔ x ∈ firstDifferences f₀ e₀ := by
  constructor
  · rintro ⟨d,least⟩
    exact ⟨(ff.differs ee x).mp d,fun y yx =>
      Classical.byContradiction fun ne => least _ (E.point_lt.mpr yx) ((ff.differs ee y).mpr ne)⟩
  rintro ⟨d,least⟩
  refine ⟨(ff.differs ee x).mpr d,?_⟩
  intro u ux diff
  obtain ⟨y,yx,rfl⟩ := E.below ux
  exact (ff.differs ee y).mp diff (least _ yx)

theorem Represents.first_entry (ff : E.Represents f f₀) (ee : E.Represents e e₀)
    (s : M.Domain) :
    FirstDifference_d f e s ↔ ∃ x ∈ firstDifferences f₀ e₀, s = E.point x := by
  constructor
  · intro d
    obtain ⟨_,_,sx,_⟩ := d.1
    obtain ⟨x,rfl,_⟩ := ff.pair sx
    exact ⟨x,(ff.first_diff ee x).mp d,rfl⟩
  rintro ⟨x,v,rfl⟩
  exact (ff.first_diff ee x).mpr v

end Ordinals
end InfinitaryCombinatorics.Constructible
