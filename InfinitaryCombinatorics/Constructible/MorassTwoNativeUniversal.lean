import InfinitaryCombinatorics.Constructible.MorassTwoNativeSlots

/-! # One row for every coded embedding

A display retains its two representing graphs. For the reverse
direction, fullness bounds the internal source by the represented
successor cardinal. This justifies using native ordinals for all
internal sources without an assumption on the rest of the model.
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

variable {F V h Γ C : M.Domain}
variable {g₀ : γ.ToType ↪o ν.ToType} {q₀ h₀ : γ.ToType ↪o η.ToType}
  {d₀ : ν.ToType ↪o η.ToType}

def CommonDisplay (E : Ordinals.{u,v} M) (g₀ : γ.ToType ↪o ν.ToType)
    (q₀ : γ.ToType ↪o η.ToType) (d₀ : ν.ToType ↪o η.ToType) (h₀ : γ.ToType ↪o η.ToType) : Prop :=
  FillsGaps g₀ d₀ h₀ ∧
    ∀ (δ : Ordinal.{u}) (m : M.Domain) (m₀ : δ.ToType ↪o γ.ToType), E.Represents m m₀ →
    ∃ p t, ∃ p₀ : δ.ToType ↪o ν.ToType, ∃ t₀ : γ.ToType ↪o η.ToType,
      E.Represents p p₀ ∧ E.Represents t t₀ ∧ Displays m₀ g₀ q₀ d₀ h₀ p₀ t₀

theorem Represents.common_iff
    (full : FullPlan_d (E.val κ) (E.val θ) (E.val γ) Γ C) (gg : E.Represents g g₀)
    (qq : E.Represents q q₀) (dd : E.Represents d d₀) (hh : E.Represents h h₀) :
    EveryEmbedding_d (E.val γ) (E.val ν) (E.val η) g q d h ↔ E.CommonDisplay g₀ q₀ d₀ h₀ := by
  constructor
  · rintro ⟨_,slots,all⟩
    refine ⟨(gg.fills_gaps dd hh).mp slots,?_⟩
    intro δ m m₀ mm
    obtain ⟨p,t,a⟩ := all _ _ (E.ordinal δ) mm.arrow
    obtain ⟨_,pp⟩ := represents_iff.mpr a.1
    obtain ⟨_,tt⟩ := represents_iff.mpr a.2.2.1
    exact ⟨p,t,_,_,pp,tt,(mm.display_iff gg qq dd hh pp tt).mp a⟩
  rintro ⟨slots,all⟩
  refine ⟨hh.arrow,(gg.fills_gaps dd hh).mpr slots,?_⟩
  intro b m ob am
  obtain ⟨δ,_,rfl⟩ := (E.members θ _).mp (full.2 _ _ ob am).1
  obtain ⟨m₀,mm⟩ := represents_iff.mpr am
  obtain ⟨_,_,_,_,pp,tt,sq⟩ := all δ m m₀ mm
  exact ⟨_,_,(mm.display_iff gg qq dd hh pp tt).mpr sq⟩

def CommonRow (E : Ordinals.{u,v} M) (κ θ γ : Ordinal.{u}) (Γ C F V x g q d h : M.Domain) : Prop :=
  FullPlan_d (E.val κ) (E.val θ) (E.val γ) Γ C ∧
    AnchoredDiagram_d (pairs E.zf) (E.val κ) (E.val θ) C F V x g q d ∧
    ∃ ξ ν η : Ordinal.{u}, ∃ g₀ : γ.ToType ↪o ν.ToType, ∃ q₀ h₀ : γ.ToType ↪o η.ToType,
      ∃ d₀ : ν.ToType ↪o η.ToType, x = E.val ξ ∧ E.Anchor κ θ ξ F V g q d g₀ q₀ d₀ ∧
        E.Represents h h₀ ∧ E.CommonDisplay g₀ q₀ d₀ h₀

theorem common_row_iff :
    UniversalRow_d (pairs E.zf) (E.val κ) (E.val θ) (E.val γ) Γ C F V x g q d h ↔
      E.CommonRow κ θ γ Γ C F V x g q d h := by
  constructor
  · rintro ⟨full,a,_,_,_,_,cx,cz,all⟩
    obtain ⟨ξ,ν,η,g₀,q₀,d₀,rfl,mark⟩ := anchor_iff.mp (a.top full.1)
    obtain ⟨_,top,_,⟨_,b⟩,gg⟩ := id mark.1.1
    obtain ⟨_,_,_,_,⟨_,_,c,xa⟩,⟨_,e⟩,qq⟩ := id mark.1
    obtain ⟨_,_,tower,_⟩ := top.top c
    have low := (tower.upper (E.ordinal θ)).low
    have xn := low.down tower.2.1.predecessor_mem xa
    obtain rfl := (low.diag.1.eq (low.down xn mark.2.1.1) cx b).1
    obtain rfl := (low.diag.1.eq xn cz e).1
    obtain ⟨_,hh⟩ := represents_iff.mpr all.1
    exact ⟨full,a,_,_,_,_,_,_,_,rfl,mark,hh,(gg.common_iff full qq mark.2.2.1 hh).mp all⟩
  rintro ⟨full,a,_,_,_,_,_,_,_,rfl,mark,hh,all⟩
  obtain ⟨_,_,_,⟨_,cx⟩,gg⟩ := id mark.1.1
  obtain ⟨_,_,_,_,_,⟨_,cz⟩,qq⟩ := id mark.1
  exact ⟨full,a,_,_,_,_,cx,cz,(gg.common_iff full qq mark.2.2.1 hh).mpr all⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
