import InfinitaryCombinatorics.Constructible.MorassTwoEndpointTables

/-! # The first nonconstant path in L

The same ordinary chart underlies the capped proper part and
the completed system. Its last width is the ordinal successor
of β. The target of the gap-two existence problem is the next
cardinal of L above β.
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
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


open YesMetaZFC.SetTheory.Ideal

namespace Universe
variable {α β ξ : Ordinal.{u}}

def EndpointPresentation (α β : Ordinal.{u}) : Prop :=
  ∃ V : L.{u}.Domain, ∃ C : Chart inner V (Order.succ α) β,
    C.Laws ∧ C.Dimensions ∧
    (∃ D U G R F A m, EndpointDrawing α β V D U G R F A m) ∧
    ∃ J G F T, EndpointTables α β V J G F T

theorem endpoint_presentation_iff (h : RegularInL α) (s : SuccessorInL α β) :
    (∃ V : L.{u}.Domain, Simplified_d (pairs innerZF) (inner.val α) (inner.val β) V ∧
      Endpoints_d (pairs innerZF) (inner.val α) (inner.val β) V) ↔ EndpointPresentation α β := by
  have le := (inner.lt.mp (h.base.next ((successor_iff _ _).mpr s)).1).le
  constructor
  · rintro ⟨V,g,⟨_,_,_,_,_,_,_,d⟩,_,_,_,_,t⟩
    obtain ⟨_,C,p,e⟩ := (simplified_code_iff h.base le).mp g
    exact ⟨V,C,p.laws,e,⟨_,_,_,_,_,_,_,(endpoint_drawing_iff h s).mp d⟩,
      _,_,_,_,(endpoint_system_iff h s (C.picture p.laws).rows.stage.diag).mp t⟩
  rintro ⟨V,C,p,e,⟨_,_,_,_,_,_,_,d⟩,_,_,_,_,t⟩
  exact ⟨V,(simplified_code_iff h.base le).mpr ⟨_,C,C.presents p,e⟩,
    ⟨_,_,_,_,_,_,_,(endpoint_drawing_iff h s).mpr d⟩,
    _,_,_,_,(endpoint_system_iff h s (C.picture p).rows.stage.diag).mpr t⟩

theorem endpoint_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL endpointConstruction) ↔
      ∀ α β : Ordinal.{u}, RegularInL α → SuccessorInL α β → EndpointPresentation α β := by
  rw [relativized_iff,endpointConstruction_iff innerZF]
  constructor
  · intro d a b h s
    exact (endpoint_presentation_iff h s).mp
      (d _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr s))
  intro d w k t hw hk r ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  have h : RegularInL a := ⟨inner.lt.mp hk,r⟩
  have s := (successor_iff a b).mp ht
  exact (endpoint_presentation_iff h s).mpr (d a b h s)

theorem endpoint_in_L (h : RegularInL α) (s : SuccessorInL α β) : EndpointPresentation α β :=
  endpoint_in_L_iff.mp (FirstOrderSemantics.sound_l zf endpointConstruction_in_L_derives) _ _ h s

theorem closedRanks_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL closedRanks) ↔
      ∀ α β : Ordinal.{u}, RegularInL α → SuccessorInL α β → ∀ ξ ≤ β, IndividualRank α β ξ := by
  rw [relativized_iff,closedRanks_iff innerZF]
  constructor
  · intro d a b h s x xb
    exact (individualRank_iff h s).mp
      (d _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr s) _
        (Le_d.of_sub innerZF (inner.ordinal x) (inner.ordinal b) (inner.le.mpr xb)))
  intro d w k t hw hk r ht x xt
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  obtain ⟨y,rfl⟩ := inner_ordinals (xt.ord ht.1)
  have h : RegularInL a := ⟨inner.lt.mp hk,r⟩
  have s := (successor_iff a b).mp ht
  exact (individualRank_iff h s).mpr (d a b h s y (inner.le.mp (xt.sub ht.1)))

theorem closed_individualRank (h : RegularInL α) (s : SuccessorInL α β) (l : ξ ≤ β) :
    IndividualRank α β ξ :=
  closedRanks_in_L_iff.mp (FirstOrderSemantics.sound_l zf closedRanks_in_L_derives) _ _ h s _ l

theorem first_individualRank (h : RegularInL α) (s : SuccessorInL α β) : IndividualRank α β β :=
  closed_individualRank h s le_rfl

theorem climbing_mark_in_L (h : RegularInL α) (s : SuccessorInL α β)
    {S : L.{u}.Domain} (stat : Oc_stationary_d (inner.val β) S) :
    ClimbingMark_d (pairs innerZF) (inner.val α) (inner.val β) S :=
  (first_individualRank_iff h s stat).mp (first_individualRank h s)

end Universe
end InfinitaryCombinatorics.Constructible
