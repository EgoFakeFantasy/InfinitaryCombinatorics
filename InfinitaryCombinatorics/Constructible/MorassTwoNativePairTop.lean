import InfinitaryCombinatorics.Constructible.MorassTwoNativePair
import InfinitaryCombinatorics.Constructible.MorassTwoCrownL
import InfinitaryCombinatorics.Constructible.MorassTwoPairTop

/-! # The joint spectrum on native ordinals

Both cells are in a single tower at time κ. The first coordinate is
κ, the second one is strictly higher, and all three output ordinals
are below the internal successor cardinal.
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

variable {F V : M.Domain}

def CriticalPair (E : Ordinals.{u,v} M) (κ θ ξ : Ordinal.{u}) (F V g q : M.Domain)
    (u : δ.ToType ↪o ν.ToType) (v : γ.ToType ↪o η.ToType) : Prop :=
  E.CriticalMark κ θ F V g u ∧ κ < ξ ∧ ξ < θ ∧ η < θ ∧
    Pt_d V (E.val κ) (E.val ξ) ∧ (∃ A, Cell_d F (E.val ξ) (E.val η) A) ∧ E.Represents q v

theorem criticalPair_iff :
    PairTop_d (pairs E.zf) (E.val κ) (E.val θ) (E.val δ) (E.val γ) F V x g q ↔
      ∃ ξ ν η : Ordinal.{u}, ∃ u : δ.ToType ↪o ν.ToType, ∃ v : γ.ToType ↪o η.ToType,
        x = E.val ξ ∧ E.CriticalPair κ θ ξ F V g q u v := by
  constructor
  · rintro ⟨mark,kx,⟨_,_,c,xa⟩,_,_,b,r⟩
    obtain ⟨_,_,t,_⟩ := mark.1.top c
    have xn := (t.upper (E.ordinal θ)).low.down t.2.1.predecessor_mem xa
    obtain ⟨ξ,xt,rfl⟩ := (E.members θ _).mp ((E.ordinal θ).transitive _ t.1 _ xa)
    obtain ⟨η,et,rfl⟩ := (E.members θ _).mp (t.2.2.2.1 _ xn _ _ b)
    obtain ⟨ν,u,l⟩ := criticalMark_iff.mp mark
    obtain ⟨v,h⟩ := represents_iff.mpr r
    exact ⟨ξ,ν,η,u,v,rfl,l,E.lt.mp kx,xt,et,⟨_,_,c,xa⟩,⟨_,b⟩,h⟩
  rintro ⟨ξ,ν,η,u,v,rfl,l,kx,_,_,pt,⟨_,b⟩,r⟩
  exact ⟨criticalMark_iff.mpr ⟨ν,u,l⟩,E.into kx,pt,E.val η,_,b,r.arrow⟩

theorem critical_pair_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    (δ < θ ∧ γ < θ) ↔
      ∃ F V g q, ∃ ξ ν η : Ordinal.{u}, ∃ u : δ.ToType ↪o ν.ToType, ∃ v : γ.ToType ↪o η.ToType,
        E.CriticalPair κ θ ξ F V g q u v := by
  rw [← E.lt,← E.lt,pair_top_iff base ht (E.ordinal δ) (E.ordinal γ)]
  constructor
  · rintro ⟨F,V,_,g,q,t⟩
    obtain ⟨_,_,_,_,_,_,c⟩ := criticalPair_iff.mp t
    exact ⟨F,V,g,q,_,_,_,_,_,c⟩
  rintro ⟨F,V,g,q,ξ,ν,η,u,v,c⟩
  exact ⟨F,V,_,g,q,criticalPair_iff.mpr ⟨ξ,ν,η,u,v,rfl,c⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
