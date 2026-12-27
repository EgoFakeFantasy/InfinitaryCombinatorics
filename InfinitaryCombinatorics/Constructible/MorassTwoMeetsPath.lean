import InfinitaryCombinatorics.Constructible.MorassTwoColumnChain

/-! # Reading the local stationary test on native paths

The mark uses three coordinates below α. At a height in its stationary
support it need only carry a chain as long as the reference path value.
Stationarity is tested against the clubs of L.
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
variable {α β γ ξ : Ordinal.{u}} {S G q : L.{u}.Domain}
variable {C : Drawing inner.coordinates G (inner.axis β) (inner.axis β)} {p : C.native.Path}

def MeetsPath (α β : Ordinal.{u}) (S : L.{u}.Domain) (f : β.ToType → β.ToType) : Prop :=
  ∃ D U W N X : L.{u}.Domain, ∃ i a v : α.ToType,
    AtTop innerZF (inner.val α) (inner.val β) D U W N ∧
    L.MemberSubset X S ∧ Oc_stationary_d (inner.val β) X ∧
    MarkBranch_d D U W (inner.val α) (inner.val β) (inner.point i) (inner.point a)
      (inner.point v) X ∧
    ∀ x : β.ToType, L.mem (inner.point x) X →
      TallColumn α (typein (α := β.ToType) (· < ·) (f x)) D U W
        (inner.point i) (inner.point v) (inner.point x)

theorem meetsPath_iff (h : RegularInL α) (s : SuccessorInL α β) (r : C.ReadsPath q p) :
    LocalTest_d (pairs innerZF) (inner.val α) (inner.val β) S q ↔ MeetsPath α β S p.val := by
  constructor
  · rintro ⟨D,U,W,N,i,a,v,X,b,sub,t,k,l⟩
    have ctx := (openProjection_iff innerZF).mp b
    obtain ⟨_,m,_⟩ := k.1 _ (h.base.next ((successor_iff _ _).mpr s)).1
    obtain ⟨e,d⟩ := k.2.1 _ m
    obtain ⟨i',rfl⟩ := inner.points e.lt
    obtain ⟨a',rfl⟩ := inner.points (ctx.original e)
    obtain ⟨v',rfl⟩ := inner.points (ctx.early_label (ctx.original e) d)
    exact ⟨D,U,W,N,X,i',a',v',ctx,sub,t,k,fun x u =>
      (tallColumn_iff h ctx).mp (l _ u _ (r.at_point x))⟩
  rintro ⟨D,U,W,N,X,i,a,v,b,sub,t,k,l⟩
  refine ⟨D,U,W,N,inner.point i,inner.point a,inner.point v,X,(openProjection_iff innerZF).mpr b,
    sub,t,k,?_⟩
  intro x m z u
  obtain ⟨j,rfl,rfl⟩ := r.decode u
  exact (tallColumn_iff h b).mpr (l j m)

theorem individualRank_iff_mark (h : RegularInL α) (s : SuccessorInL α β)
    (stat : Oc_stationary_d (inner.val β) S)
    (n : NarrowLevels_d G (inner.val β) (inner.val β)) (r : C.ReadsPath q p)
    (rank : C.HasPosition p (inner.axis ξ)) : IndividualRank α β ξ ↔ MeetsPath α β S p.val := by
  have ht := (successor_iff _ _).mpr s
  have hb : RegularInL β := ⟨h.1.trans (inner.lt.mp (h.base.next ht).1),(h.base.next ht).2.reg⟩
  rw [← individualRank_iff h s,← meetsPath_iff h s r]
  exact (localTest_iff h.base ht stat C.rows.stage.diag n ((path_position_in_L_iff hb r).mpr rank)).symm

theorem initial_individualRank (h : RegularInL α) (s : SuccessorInL α β)
    (m : ξ < β) : IndividualRank α β ξ := by
  apply (individualRank_iff h s).mp
  have a := (initialRanks_iff innerZF).mp (initialRanks_models zfl)
  exact a _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr s) _ (inner.into m)

theorem first_individualRank_iff (h : RegularInL α) (s : SuccessorInL α β)
    (stat : Oc_stationary_d (inner.val β) S) :
    IndividualRank α β β ↔ ClimbingMark_d (pairs innerZF) (inner.val α) (inner.val β) S :=
  (individualRank_iff h s).symm.trans (climbing_iff h.base ((successor_iff _ _).mpr s) stat).symm

theorem localGoal_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL localGoal) ↔
      ∀ α β γ : Ordinal.{u}, RegularInL α → SuccessorInL α β → SuccessorInL β γ →
        ∀ ξ < γ, IndividualRank α β ξ := by
  rw [← rankGoal_in_L_iff,relativized_iff,relativized_iff]
  exact local_rank_goals zfl

end Universe
end InfinitaryCombinatorics.Constructible
