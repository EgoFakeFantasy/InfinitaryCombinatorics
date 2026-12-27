import InfinitaryCombinatorics.Constructible.MorassTwoBranchCoding

/-! # Reading the branch and limit rules in the object model

Factor comparisons with a common target, find the actual parent and
transfer the two independent limit requirements through the chart.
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
namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {Γ κ : Ordinal.{u}}
variable {B : M.Domain} {d : OrdinalForest κ Γ}

theorem ReadsForest.plan (a : E.ReadsForest B d) :
    ForestPlan_d (E.val κ) (E.val Γ) B := by
  refine ⟨E.ordinal Γ,E.le.mpr d.length_le,a.rows,?_,a.unique,?_,?_,?_,?_⟩
  · intro j jg w A c
    obtain ⟨j,rfl⟩ := E.points jg
    rw [a.cell c]
    exact E.into (d.narrow j)
  · intro j jg i u v A C t ci cj m
    obtain ⟨j,rfl⟩ := E.points jg
    obtain ⟨i,_,rfl⟩ := E.below m.1
    rw [a.cell ci,a.cell cj]
    exact (a.represents m).arrow
  · intro k kg i j t s m n ij
    obtain ⟨k,rfl⟩ := E.points kg
    obtain ⟨j,_,rfl⟩ := E.below n.1
    obtain ⟨i,_,rfl⟩ := E.below m.1
    obtain ⟨p,r⟩ := d.factor (a.edge m) (a.edge n) (E.point_lt.mp ij)
    obtain ⟨_,v,u⟩ := a.leg i j p
    exact ⟨_,v,(u.product_iff (a.represents n) (a.represents m)).mpr r⟩
  · intro j jg p jp
    obtain ⟨j,rfl⟩ := E.points jg
    obtain ⟨_,_,rfl⟩ := E.below jp.predecessor_mem
    obtain ⟨i,e,mx⟩ := d.parent (E.last.mp jp)
    obtain ⟨_,m,_⟩ := a.leg i j e
    refine ⟨_,_,m,?_⟩
    intro k _ n
    obtain ⟨k,_,rfl⟩ := E.below n.1
    rcases (mx k (a.edge n)).eq_or_lt with rfl|l
    · exact .inl rfl
    exact .inr (E.point_lt.mpr l)
  intro j jg lim
  obtain ⟨j,rfl⟩ := E.points jg
  obtain ⟨_,l⟩ := lim.2.1
  obtain ⟨i,ij,_⟩ := E.below l
  obtain ⟨more,cover⟩ := d.limit j ⟨i,ij⟩ (E.no_last lim)
  constructor
  · intro k kj
    obtain ⟨k,h,rfl⟩ := E.below kj
    obtain ⟨r,e,kr⟩ := more k h
    obtain ⟨_,m,_⟩ := a.leg r j e
    exact ⟨_,_,m,E.point_lt.mpr kr⟩
  intro w C c z zw
  rw [a.cell c] at zw
  obtain ⟨z,rfl⟩ := E.points zw
  obtain ⟨k,kj,r⟩ := cover z
  obtain ⟨_,m,p⟩ := a.leg k j kj
  obtain ⟨_,e⟩ := (p.range_iff z).mp r
  exact ⟨_,_,_,m,e⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
