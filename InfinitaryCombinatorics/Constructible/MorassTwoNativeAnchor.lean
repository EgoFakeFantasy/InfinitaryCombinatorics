import InfinitaryCombinatorics.Constructible.MorassTwoAnchorLaw
import InfinitaryCombinatorics.Constructible.MorassTwoBranchL

/-! # Native order types inside the gaps of a horizontal map

Read the horizontal map from the same two cells as the marks.
The marked inputs form a subset of its order gaps. The equation
for the upper mark and this inclusion also recover the internal code.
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

variable {F V : M.Domain} {g₀ : γ.ToType ↪o ν.ToType} {d₀ : ν.ToType ↪o η.ToType}

theorem Represents.mark_gaps (gg : E.Represents g g₀) (dd : E.Represents d d₀) :
    MarkGaps_d g d ↔ Set.range g₀ ⊆ orderGaps d₀ := by
  constructor
  · rintro gaps _ ⟨x,rfl⟩
    exact (dd.order_gaps _).mp (gaps _ _ (gg.2 x))
  intro gaps u v uv
  obtain ⟨x,rfl,rfl⟩ := gg.pair uv
  exact (dd.order_gaps _).mpr (gaps ⟨x,rfl⟩)

def Anchor (E : Ordinals.{u,v} M) (κ θ ξ : Ordinal.{u}) (F V g q d : M.Domain)
    (p : γ.ToType ↪o ν.ToType) (s : γ.ToType ↪o η.ToType)
    (t : ν.ToType ↪o η.ToType) : Prop :=
  E.CriticalPair κ θ ξ F V g q p s ∧ Leg_d F (E.val κ) (E.val ξ) d ∧
    E.Represents d t ∧ (∀ i, t (p i) = s i) ∧ Set.range p ⊆ orderGaps t

theorem anchor_iff :
    AnchorTop_d (pairs E.zf) (E.val κ) (E.val θ) (E.val γ) F V x g q d ↔
      ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType, ∃ s : γ.ToType ↪o η.ToType,
      ∃ t : ν.ToType ↪o η.ToType, x = E.val ξ ∧ E.Anchor κ θ ξ F V g q d p s t := by
  constructor
  · rintro ⟨v,h,prod,gaps⟩
    obtain ⟨ξ,ν,η,p,s,rfl,mark⟩ := criticalPair_iff.mp v
    obtain ⟨_,_,_,_,⟨_,_,c,xa⟩,⟨_,cz⟩,ss⟩ := id mark
    obtain ⟨_,top,_,⟨_,cx⟩,pp⟩ := mark.1
    obtain ⟨_,_,tower,_⟩ := top.top c
    have low := (tower.upper (E.ordinal θ)).low
    have xn := low.down tower.2.1.predecessor_mem xa
    obtain ⟨t,tt⟩ := represents_iff.mpr (low.arrow xn cx cz h)
    exact ⟨ξ,ν,η,p,s,t,rfl,mark,h,tt,(pp.product_iff tt ss).mp prod,(pp.mark_gaps tt).mp gaps⟩
  rintro ⟨ξ,ν,η,p,s,t,rfl,mark,h,tt,prod,gaps⟩
  have pp := mark.1.2.2.2.2
  have ss := mark.2.2.2.2.2.2
  exact ⟨criticalPair_iff.mpr ⟨ξ,ν,η,p,s,rfl,mark⟩,h,(pp.product_iff tt ss).mpr prod,
    (pp.mark_gaps tt).mpr gaps⟩

theorem anchor_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    γ < θ ↔ ∃ F V g q d, ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType,
      ∃ s : γ.ToType ↪o η.ToType, ∃ t : ν.ToType ↪o η.ToType,
        E.Anchor κ θ ξ F V g q d p s t := by
  rw [← E.lt,anchor_top_iff base ht (E.ordinal γ)]
  constructor
  · rintro ⟨_,_,_,_,_,_,h⟩
    obtain ⟨_,_,_,_,_,_,_,v⟩ := anchor_iff.mp h
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,v⟩
  rintro ⟨_,_,_,_,_,ξ,_,_,_,_,_,v⟩
  exact ⟨_,_,_,_,_,_,anchor_iff.mpr ⟨ξ,_,_,_,_,_,rfl,v⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
