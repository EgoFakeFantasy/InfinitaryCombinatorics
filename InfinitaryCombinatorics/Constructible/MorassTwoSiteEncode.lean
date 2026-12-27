import InfinitaryCombinatorics.Constructible.MorassTwoSiteCoding

/-! # From native composition and coverage to an internal plan

All earlier indices of a represented ordinal are available in the
chart. Thus the native composition and limit laws apply to every
internal comparison in the table.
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
variable {B : M.Domain} {d : OrdinalDiagram κ Γ}

theorem ReadsPlan.plan (a : E.ReadsPlan B d) :
    OrdinalPlan_d (E.val κ) (E.val Γ) B := by
  refine ⟨E.ordinal Γ,E.le.mpr d.length_le,a.rows,?_,?_,a.unique,?_,?_,?_⟩
  · intro j jg w A c
    obtain ⟨j,rfl⟩ := E.points jg
    rw [a.cell c]
    exact E.into (d.narrow j)
  · intro j jg i ij
    obtain ⟨j,rfl⟩ := E.points jg
    obtain ⟨i,l,rfl⟩ := E.below ij
    obtain ⟨_,m,_⟩ := a.leg i j l
    exact ⟨_,m⟩
  · intro j jg i u v A C t ci cj m
    obtain ⟨j,rfl⟩ := E.points jg
    obtain ⟨i,_,rfl⟩ := E.below m.1
    rw [a.cell ci,a.cell cj]
    exact (a.represents m).arrow
  · intro k kg i j t s r m n p
    obtain ⟨k,rfl⟩ := E.points kg
    obtain ⟨j,jk,rfl⟩ := E.below n.1
    obtain ⟨i,ij,rfl⟩ := E.below m.1
    exact ((a.represents m).product_iff (a.represents n) (a.represents p)).mpr
      (d.compose i j k ij jk)
  intro j jg lim w C c z zw
  obtain ⟨j,rfl⟩ := E.points jg
  obtain ⟨_,l⟩ := lim.2.1
  obtain ⟨i,ij,_⟩ := E.below l
  rw [a.cell c] at zw
  obtain ⟨z,rfl⟩ := E.points zw
  obtain ⟨k,kj,r⟩ := d.cover j ⟨i,ij⟩ (E.no_last lim) z
  obtain ⟨_,m,p⟩ := a.leg k j kj
  obtain ⟨_,e⟩ := (p.range_iff z).mp r
  exact ⟨_,_,_,m,e⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
