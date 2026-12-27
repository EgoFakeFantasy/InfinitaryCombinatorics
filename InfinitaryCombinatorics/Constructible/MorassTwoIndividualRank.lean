import InfinitaryCombinatorics.Constructible.MorassTwoPosition
import MorassTwoDirectWidth

/-! # The individual rank criterion in L

Every ordinal below the internal second successor may use its own
projection, drawing and path. A single drawing for a large family
is obtained by concentration. All size tests remain internal.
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


namespace Universe
variable {α β γ ξ : Ordinal.{u}}

def IndividualRank (α β ξ : Ordinal.{u}) : Prop :=
  ∃ D U V G R F A m : L.{u}.Domain, AtTop innerZF (inner.val α) (inner.val β) D U V G ∧
    InducedLimit_d D U V (inner.val α) (inner.val β) R F A ∧
    ∃ C : Drawing inner.coordinates F (inner.axis β) (inner.axis β),
      ∃ p, C.ReadsPath m p ∧ C.HasPosition p (inner.axis ξ)

def JointAtlas (α β : Ordinal.{u}) : Prop :=
  ∃ D U V G R F A Q : L.{u}.Domain, AtTop innerZF (inner.val α) (inner.val β) D U V G ∧
    InducedLimit_d D U V (inner.val α) (inner.val β) R F A ∧
      inner.coordinates.NativeLargeAtlas (inner.axis α) (inner.axis β) F U A Q

theorem individualRank_iff (h : RegularInL α) (s : SuccessorInL α β) :
    Reachable_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val ξ) ↔
      IndividualRank α β ξ := by
  have ht := (successor_iff _ _).mpr s
  have hb : RegularInL β := ⟨h.1.trans (inner.lt.mp (h.base.next ht).1),(h.base.next ht).2.reg⟩
  constructor
  · rintro ⟨D,U,V,G,R,F,A,m,b,i,k⟩
    have a := (openProjection_iff innerZF).mp b
    have n := (a.panel_bounds h.base ht i).2.2
    have z : RowDomain inner.coordinates F (inner.axis β) (inner.axis β) := by
      have c : PanelLimit innerZF D (inner.val α) U V (inner.val α) G (inner.val β) R F :=
        ⟨⟨a.toLimitProjection,i.1⟩,i.2.1⟩
      refine ⟨c.stage,?_⟩
      rintro j x ⟨_,_,d,u⟩
      exact ht.1.transitive _ (n _ (inner.coordinates.point_mem j) _ _ d) _ u
    obtain ⟨p,r⟩ := z.picture.read_path k.path
    exact ⟨D,U,V,G,R,F,A,m,a,i,z.picture,p,r,(path_position_in_L_iff hb r).mp k⟩
  rintro ⟨D,U,V,G,R,F,A,m,a,i,C,p,r,k⟩
  exact ⟨D,U,V,G,R,F,A,m,(openProjection_iff innerZF).mpr a,i,(path_position_in_L_iff hb r).mpr k⟩

theorem individualRanks_iff (h : RegularInL α) (s : SuccessorInL α β) :
    UnboundedRanks_d (pairs innerZF) (inner.val α) (inner.val β) (inner.val γ) ↔
      ∀ ξ < γ, IndividualRank α β ξ := by
  rw [unbounded_iff innerZF]
  refine ⟨fun a _ l => (individualRank_iff h s).mp (a _ (inner.into l)),?_⟩
  intro a x m
  obtain ⟨i,rfl⟩ := inner_ordinals ((inner.ordinal γ).mem m)
  exact (individualRank_iff h s).mpr (a i (inner.lt.mp m))

theorem individualRanks_iff_joint (h : RegularInL α) (s : SuccessorInL α β)
    (t : SuccessorInL β γ) : (∀ ξ < γ, IndividualRank α β ξ) ↔ JointAtlas α β := by
  have ht := (successor_iff _ _).mpr s
  have hu := (successor_iff _ _).mpr t
  have a := small_power_of_constructible h.base ht (zfl.2 _ .constructible)
  rw [← individualRanks_iff h s,ranks_iff h.base ht hu a]
  constructor
  · rintro ⟨Q,D,U,V,G,R,F,A,b,i,k⟩
    exact ⟨D,U,V,G,R,F,A,Q,(openProjection_iff innerZF).mp b,i,
      (inner.coordinates.large_atlas_iff (J := inner.axis α) (T := inner.axis β) h.base ht).mp k⟩
  rintro ⟨D,U,V,G,R,F,A,Q,b,i,k⟩
  exact ⟨Q,D,U,V,G,R,F,A,(openProjection_iff innerZF).mpr b,i,
    (inner.coordinates.large_atlas_iff (J := inner.axis α) (T := inner.axis β) h.base ht).mpr k⟩

theorem of_individualRanks (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ)
    (all : ∀ ξ < γ, IndividualRank α β ξ) : NativeMorassTwo inner α β γ := by
  obtain ⟨_,U,_,_,_,F,A,Q,_,_,a⟩ := (individualRanks_iff_joint h s t).mp all
  exact (large_atlas_in_L_iff h s t).mp ⟨F,U,A,Q,a⟩

theorem rankGoal_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL rankGoal) ↔
      ∀ α β γ : Ordinal.{u}, RegularInL α → SuccessorInL α β → SuccessorInL β γ →
        ∀ ξ < γ, IndividualRank α β ξ := by
  rw [relativized_iff,rankGoal_iff innerZF]
  constructor
  · intro d a b c h s t
    exact (individualRanks_iff h s).mp (d _ _ _ _ inner.omega (inner.into h.1)
      h.2 ((successor_iff _ _).mpr s) ((successor_iff _ _).mpr t))
  intro d w k t u hw hk r ht hu
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals r.isCardinal.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  obtain ⟨c,rfl⟩ := inner_ordinals hu.1
  have p : RegularInL a := ⟨inner.lt.mp hk,r⟩
  have q := (successor_iff a b).mp ht
  exact (individualRanks_iff p q).mpr (d a b c p q ((successor_iff _ _).mp hu))

end Universe
end InfinitaryCombinatorics.Constructible
