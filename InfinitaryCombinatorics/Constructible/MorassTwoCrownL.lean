import InfinitaryCombinatorics.Constructible.MorassTwoCrownRealize

/-! # The critical row in the constructible universe

Take the internal successor cardinal of L. All comparisons into the last row
are realized at the same time as the comparisons between earlier sites.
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

variable {κ θ δ : Ordinal.{u}}

theorem critical_mark_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    δ < θ ↔ ∃ F W g, ∃ ν : Ordinal.{u}, ∃ p : δ.ToType ↪o ν.ToType,
      inner.CriticalMark κ θ F W g p :=
  Ordinals.critical_spectrum base.base ((successor_iff _ _).mpr ht)

theorem critical_cone_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    δ < θ ↔ ∃ Γ B, ∃ d : OrdinalDiagram κ κ, ∃ q : OrdinalCone d δ,
      inner.ReadsCone Γ B d q ∧ inner.RealizesCone θ B d q := by
  have t := (successor_iff _ _).mpr ht
  constructor
  · intro dt
    obtain ⟨Γ,B,p⟩ := terminal_plan base.base t (inner.into dt)
    obtain ⟨d,q,a⟩ := Ordinals.read_cone base.base p
    exact ⟨Γ,B,d,q,a,a.realize base.base t dt⟩
  rintro ⟨_,_,_,_,_,r⟩
  obtain ⟨_,_,_,_,_,_,F,W,g,_,ν,p,h,_⟩ := r
  exact (critical_mark_in_L_iff base ht).mpr ⟨F,W,g,ν,p,h⟩

end Universe
end InfinitaryCombinatorics.Constructible
