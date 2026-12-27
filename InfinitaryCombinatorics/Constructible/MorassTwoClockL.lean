import InfinitaryCombinatorics.Constructible.MorassTwoClockTower

/-! # Reading all the coded cones in L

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

theorem clock_tower_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    γ < θ ↔ ∃ F V x g q d, inner.ClockTower κ θ γ F V x g q d :=
  Ordinals.clock_spectrum base.base ((successor_iff _ _).mpr ht)

end Universe
end InfinitaryCombinatorics.Constructible
