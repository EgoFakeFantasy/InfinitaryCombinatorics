import InfinitaryCombinatorics.Constructible.MorassTwoEntrances
import InfinitaryCombinatorics.Constructible.MorassTwoPrepared
import InfinitaryCombinatorics.Constructible.MorassTwoNative

/-! # The direct construction on native ordinals

The same chart reads the terminal upper table and its projection.
The lower terminal parameter is β, the first successor as computed in
L. This result has no hypothesis about agreement with ambient cardinals.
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


variable {α β γ : Ordinal.{u}} {U V : M.Domain} {O : Ordinals.{u,v} M}

def ProjectedOnCode (O : Ordinals.{u,v} M) (α β γ : Ordinal.{u}) (D U V : M.Domain) : Prop :=
  ∃ C : Chart O D (Order.succ β) γ, ∃ h : C.Laws,
    ∃ S : Stages (C.native h) (Order.succ α).ToType, C.ReadsFamily h U S.θ S.F ∧
      C.Dimensions ∧ C.LowRows α ∧ UpperSizes O U S.θ ∧
      ∃ W : RowDomain O.coordinates V (O.axis (Order.succ α)) (O.axis (Order.succ β)),
        S.IsProjection W.diagram

theorem projectedOnCode_iff (base : Base O.zf (O.val omega0) (O.val α))
    (ht : M.IsHartogsNumber (pairs O.zf) (O.val β) (O.val α)) (l : β ≤ γ) :
    (System_d (pairs O.zf) (O.val α) (O.val β) (O.val γ) D U ∧
      Projects_d U V (O.val (Order.succ α)) ∧ Diagram_d V (O.val (Order.succ α))) ↔
      ProjectedOnCode O α β γ D U V := by
  rw [two_code_iff base ht l]
  constructor
  · rintro ⟨⟨C,h,S,r,d,n,w⟩,p⟩
    have b : (C.picture h).ReadsFamily (J := O.axis (Order.succ α)) U S.θ S.F := r
    exact ⟨C,h,S,r,d,n,w,b.projection_iff.mp p⟩
  rintro ⟨C,h,S,r,d,n,w,p⟩
  have b : (C.picture h).ReadsFamily (J := O.axis (Order.succ α)) U S.θ S.F := r
  exact ⟨⟨C,h,S,r,d,n,w⟩,b.projection_iff.mpr p⟩

namespace Universe
variable {V R P D U J G X E A F T : L.{u}.Domain}

/-- All codes are retained, including the response to the request R and
the table of panel pieces available for a change of terminal row. -/
def DirectTables (α β : Ordinal.{u}) (V R P D U J G X E A F T : L.{u}.Domain) : Prop :=
  inner.coordinates.FreeRoute (inner.axis α) V R P D U ∧
  L.SuccessorOf J (inner.val β) ∧ L.SuccessorOf G (inner.val α) ∧
  AtTop innerZF (inner.val α) (inner.val β) D U V G ∧
  ResetLift_d D U V (inner.val α) (inner.val β) J G X E A F T ∧
  ProjectedOnCode inner α β β F T V ∧
  ∀ Y, Diagram_d Y J → Copies_d (inner.val β) E Y →
    ∃ S, ProjectedEnd_d Y U V A (inner.val α) (inner.val β) J G S ∧
      Upper_d (pairs innerZF) (inner.val α) (inner.val β) Y S

theorem direct_system_iff (h : RegularInL α) (s : SuccessorInL α β)
    (st : Stage innerZF V (inner.val (Order.succ α))) :
    DirectSystem_d (pairs innerZF) (inner.val α) (inner.val β) V R P D U J G X E A F T ↔
      DirectTables α β V R P D U J G X E A F T := by
  have ht := (successor_iff _ _).mpr s
  have eq := projectedOnCode_iff (D := F) (U := T) (V := V) h.base ht le_rfl
  have free := inner.coordinates.freeRoute_iff (V := V) (R := R) (P := P) (D := D) (U := U)
    (inner.axis α)
  constructor
  · rintro ⟨p,jt,gk,q,z,sys,over⟩
    have top := (openProjection_iff innerZF).mp q
    have d : Diagram_d V (inner.val α) := by
      have sub := st.ord.transitive _ (inner.successor α).predecessor_mem
      exact ⟨⟨fun _ m => st.diag.1.1 _ (sub _ m),fun _ m => st.diag.1.2 _ (sub _ m)⟩,
        fun _ m => st.diag.2 _ (sub _ m)⟩
    have proj := z.2.2.2.2.2.2.1
    have same := same_successor innerZF gk (inner.successor α)
    exact ⟨free.mp ⟨p,d⟩,jt,gk,top,z,eq.mp ⟨sys,same ▸ proj,st.diag⟩,over⟩
  rintro ⟨p,jt,gk,q,z,sys,over⟩
  exact ⟨(free.mpr p).1,jt,gk,(openProjection_iff innerZF).mpr q,z,(eq.mpr sys).1,over⟩

def DirectPresentation (α β : Ordinal.{u}) : Prop :=
  ∃ V : L.{u}.Domain, ∃ C : Chart inner V (Order.succ α) β, ∃ g : C.Laws,
    C.Dimensions ∧ Prepared (C.native g) ⊤ ∧
    ∀ R : L.{u}.Domain, ∃ P D U J G X E A F T,
      DirectTables α β V R P D U J G X E A F T

theorem direct_presentation_iff (h : RegularInL α) (s : SuccessorInL α β) :
    (∃ V : L.{u}.Domain, Simplified_d (pairs innerZF) (inner.val α) (inner.val β) V ∧
      Pattern_d V (inner.val α) ∧ DirectSystems_d (pairs innerZF) (inner.val α) (inner.val β) V) ↔
      DirectPresentation α β := by
  have l := (inner.lt.mp (h.base.next ((successor_iff _ _).mpr s)).1).le
  constructor
  · rintro ⟨V,v,p,t⟩
    obtain ⟨C,g,d,w⟩ := (prepared_code_iff h.base l).mp ⟨v,p⟩
    refine ⟨V,C,g,d,w,?_⟩
    intro R
    obtain ⟨_,_,_,_,_,_,_,_,_,_,a⟩ := t R
    exact ⟨_,_,_,_,_,_,_,_,_,_,(direct_system_iff h s (C.picture g).rows.stage).mp a⟩
  rintro ⟨V,C,g,d,w,t⟩
  obtain ⟨v,p⟩ := (prepared_code_iff h.base l).mpr ⟨C,g,d,w⟩
  refine ⟨V,v,p,?_⟩
  intro R
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a⟩ := t R
  exact ⟨_,_,_,_,_,_,_,_,_,_,(direct_system_iff h s (C.picture g).rows.stage).mpr a⟩

theorem direct_in_L_iff :
    Universe.V.{u}.SatisfiesSentence (Thinning.inL directConstruction) ↔
      ∀ α β : Ordinal.{u}, RegularInL α → SuccessorInL α β → DirectPresentation α β := by
  rw [relativized_iff,directConstruction_iff innerZF]
  constructor
  · intro d a b h s
    exact (direct_presentation_iff h s).mp
      (d _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr s))
  intro d w k t hw hk r ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  have h : RegularInL a := ⟨inner.lt.mp hk,r⟩
  have s := (successor_iff a b).mp ht
  exact (direct_presentation_iff h s).mpr (d a b h s)

theorem direct_in_L (h : RegularInL α) (s : SuccessorInL α β) : DirectPresentation α β :=
  direct_in_L_iff.mp (FirstOrderSemantics.sound_l zf directConstruction_in_L_derives) _ _ h s

end Universe
end InfinitaryCombinatorics.Constructible
