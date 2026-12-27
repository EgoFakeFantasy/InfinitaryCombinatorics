import InfinitaryCombinatorics.Constructible.MorassTwoNativeUniversal
import InfinitaryCombinatorics.Constructible.MorassTwoAnchorL

/-! # A single terminal row for all constructible input embeddings

The quantifier is over embeddings represented in L. The unused
slots and the tower are already fixed when the embedding is supplied.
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

theorem universal_row_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    γ < θ ↔ ∃ Γ C F V x g q d h, inner.CommonRow κ θ γ Γ C F V x g q d h := by
  rw [← inner.lt,universal_row_iff base.base ((successor_iff _ _).mpr ht) (inner.ordinal γ)]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,r⟩
    exact ⟨_,_,_,_,_,_,_,_,_,Ordinals.common_row_iff.mp r⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,r⟩
  exact ⟨_,_,_,_,_,_,_,_,_,Ordinals.common_row_iff.mpr r⟩

end Universe
end InfinitaryCombinatorics.Constructible
