import InfinitaryCombinatorics.Constructible.MorassTwoPairEndpoint

/-! # Joint critical ends in L

Use the internal successor cardinal and the actual constructible
codes for the two ordinal systems.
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

variable {κ θ δ γ : Ordinal.{u}}

theorem critical_pair_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    (δ < θ ∧ γ < θ) ↔
      ∃ F V g q, ∃ ξ ν η : Ordinal.{u}, ∃ u : δ.ToType ↪o ν.ToType, ∃ v : γ.ToType ↪o η.ToType,
        inner.CriticalPair κ θ ξ F V g q u v :=
  Ordinals.critical_pair_spectrum base.base ((successor_iff _ _).mpr ht)

theorem critical_cones_in_L_iff (base : RegularInL κ) (ht : SuccessorInL κ θ) :
    (δ < θ ∧ γ < θ) ↔
      ∃ Γ Λ B C, ∃ b c : OrdinalDiagram κ κ, ∃ o : OrdinalCone b δ, ∃ r : OrdinalCone c γ,
        inner.ReadsCone Γ B b o ∧ inner.ReadsCone Λ C c r ∧ inner.RealizesPair θ B C b c o r := by
  have t := (successor_iff _ _).mpr ht
  constructor
  · rintro ⟨dt,gt⟩
    obtain ⟨Γ,B,u⟩ := terminal_plan base.base t (inner.into dt)
    obtain ⟨Λ,C,v⟩ := terminal_plan base.base t (inner.into gt)
    obtain ⟨b,o,a⟩ := Ordinals.read_cone base.base u
    obtain ⟨c,r,d⟩ := Ordinals.read_cone base.base v
    exact ⟨Γ,Λ,B,C,b,c,o,r,a,d,a.realize_pair d base.base t dt gt⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,R⟩
  obtain ⟨_,_,_,_,F,V,g,q,ξ,ν,η,u,v,_,_,_,m,_⟩ := R
  exact (critical_pair_in_L_iff base ht).mpr ⟨F,V,g,q,ξ,ν,η,u,v,m⟩

end Universe
end InfinitaryCombinatorics.Constructible
