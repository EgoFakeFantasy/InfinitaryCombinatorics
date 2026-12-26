import InfinitaryCombinatorics.StrongGuessing.ReadTargets
import InfinitaryCombinatorics.Constructible.DiamondInL

/-! # One constructible code for the entire target relation

Quantifying only over individually constructible sections would
allow an external family. The relation code records every pair in
the same set, so internal and native quantifiers agree.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

open YesMetaZFC.Model.SmallGraph
namespace Universe
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {a : α.ToType → Set θ.ToType} {b : θ.ToType → Set θ.ToType}


def relationCode (a : α.ToType → Set θ.ToType) : SG_set.{u} :=
  collect (fun p : {p : α.ToType × θ.ToType // p.2 ∈ a p.1} =>
    pair (ordinals.point p.val.1) (ordinals.point p.val.2))

theorem mem_relationCode (a : α.ToType → Set θ.ToType) (z : V.{u}.Domain) :
    V.mem z (relationCode a) ↔
      ∃ i y, y ∈ a i ∧ KPair_d V z (ordinals.point i) (ordinals.point y) := by
  refine (mem_collect _ _).trans ⟨?_,?_⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,_,p.property,pair_spec _ _⟩
  rintro ⟨i,y,h,k⟩
  exact ⟨⟨(i,y),h⟩,kpair_unique_l V zf.1 k (pair_spec _ _)⟩

theorem relation_entry (a : α.ToType → Set θ.ToType) (i y) :
    y ∈ a i ↔ Rd_entry_d (ordinals.point i) (ordinals.point y) (relationCode a) := by
  constructor
  · intro m
    exact ⟨_,pair_spec _ _,(mem_relationCode a _).mpr ⟨i,y,m,pair_spec _ _⟩⟩
  rintro ⟨z,k,h⟩
  obtain ⟨j,x,m,t⟩ := (mem_relationCode _ _).mp h
  obtain ⟨r,s⟩ := kpair_injective_l V k t
  obtain rfl := ordinals.point_inj r
  obtain rfl := ordinals.point_inj s
  exact m

theorem full_relation (a : α.ToType → Set θ.ToType) : ordinals.HasRelation a := by
  refine ⟨_,?_,relation_entry a⟩
  intro z m
  obtain ⟨i,y,_,k⟩ := (mem_relationCode _ _).mp m
  exact ⟨_,ordinals.point_mem i,_,ordinals.point_mem y,k⟩

theorem outer_relation {A : L.{u}.Domain} (g : inner.RelationGraph a A) :
    A.val = relationCode a := by
  apply zf.1.eq_of_same_members
  intro z
  rw [full,mem_relationCode]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨i,ik,y,yt,k⟩ := g.1 p m
    obtain ⟨j,rfl⟩ := inner.points ik
    obtain ⟨x,rfl⟩ := inner.points yt
    exact ⟨j,x,(g.2 _ _).mpr ⟨p,k,m⟩,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp k⟩
  rintro ⟨i,y,m,k⟩
  obtain ⟨p,t,h⟩ := (g.2 i y).mp m
  exact ⟨p,h,kpair_unique_l V zf.1 ((l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp t) k⟩

def RelationInL (a : α.ToType → Set θ.ToType) := L_d (M := V) (relationCode a)

theorem inner_relation_iff (a : α.ToType → Set θ.ToType) :
    inner.HasRelation a ↔ RelationInL a := by
  constructor
  · rintro ⟨A,g⟩
    exact (show L_d (M := V) (relationCode a) from outer_relation g ▸ A.property)
  intro h
  let A : L.{u}.Domain := ⟨relationCode a,h⟩
  refine ⟨A,?_,?_⟩
  · intro p m
    obtain ⟨i,y,_,k⟩ := (mem_relationCode a p.val).mp m
    exact ⟨_,inner.point_mem i,_,inner.point_mem y,
      (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr k⟩
  intro i y
  rw [relation_entry]
  constructor
  · rintro ⟨z,k,t⟩
    obtain ⟨p,m,rfl⟩ := (full A z).mp t
    exact ⟨p,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr k,m⟩
  rintro ⟨p,k,m⟩
  exact ⟨p.val,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp k,m⟩

end Universe

end InfinitaryCombinatorics.Constructible
