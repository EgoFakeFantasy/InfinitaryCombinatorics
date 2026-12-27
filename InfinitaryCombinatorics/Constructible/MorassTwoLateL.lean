import InfinitaryCombinatorics.Constructible.MorassTwoLateNative

/-! # Cofinalities of the permanent horizontal gaps in L

Use the internal successor cardinal of L throughout. The ambient
cardinality of a coded ordinal is irrelevant to the bound.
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
namespace Universe

variable {κ θ γ : Ordinal.{u}}

theorem late_anchor_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    γ < θ ↔ ∃ F V g q d, ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType,
      ∃ s : γ.ToType ↪o η.ToType, ∃ t : ν.ToType ↪o η.ToType,
        inner.LateAnchor κ θ ξ F V g q d p s t :=
  Ordinals.late_anchor_spectrum base.base ((successor_iff _ _).mpr ht)

end Universe
end InfinitaryCombinatorics.Constructible
