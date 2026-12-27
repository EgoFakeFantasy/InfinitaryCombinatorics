import InfinitaryCombinatorics.Constructible.MorassTwoSiteEncode

/-! # Decoding all comparisons in a represented ordinal plan

Read every width below κ and every graph between two of these widths.
The resulting native system has exactly the prescribed coverage at
nonzero limits, including those of countable cofinality.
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

theorem ordinalPlan_iff :
    OrdinalPlan_d (E.val κ) (E.val Γ) B ↔
      ∃ d : OrdinalDiagram κ Γ, E.ReadsPlan B d := by
  refine ⟨?_,fun ⟨_,a⟩ => a.plan⟩
  intro a
  have cells (i : Γ.ToType) : ∃ w < κ, ∃ A, Cell_d B (E.point i) (E.val w) A := by
    obtain ⟨_,_,c⟩ := a.rows.cell (E.point_mem i)
    obtain ⟨w,l,rfl⟩ := (E.members κ _).mp (a.small (E.point_mem i) c)
    exact ⟨w,l,_,c⟩
  choose w narrow rows using cells
  have cmp (i j : Γ.ToType) (ij : i < j) :
      ∃ f : (w i).ToType ↪o (w j).ToType, ∃ t,
        Map_d B (E.point i) (E.point j) t ∧ E.Represents t f := by
    obtain ⟨_,ci⟩ := rows i
    obtain ⟨_,cj⟩ := rows j
    obtain ⟨_,m⟩ := a.leg (E.point_mem j) (E.point_lt.mpr ij)
    obtain ⟨f,r⟩ := represents_iff.mpr (a.arrow (E.point_mem j) ci cj m)
    exact ⟨f,_,m,r⟩
  choose leg spec using cmp
  refine ⟨⟨E.le.mp a.2.1,w,narrow,leg,?_,?_⟩,a.rows,fun _ m _ _ _ => a.unique m,rows,spec⟩
  · intro i j k ij jk
    obtain ⟨_,m,p⟩ := spec i j ij
    obtain ⟨_,n,q⟩ := spec j k jk
    obtain ⟨_,u,r⟩ := spec i k (ij.trans jk)
    exact (p.product_iff q r).mp (a.product (E.point_mem k) m n u)
  rintro j ⟨i,ij⟩ last z
  obtain ⟨_,cj⟩ := rows j
  have jg := E.point_mem j
  obtain ⟨_,_,_,m,e⟩ := a.covers jg (E.point_limit ij last) cj (E.point_mem z)
  obtain ⟨k,kj,rfl⟩ := E.below m.1
  obtain ⟨_,n,r⟩ := spec k j kj
  obtain rfl := a.unique jg m n
  exact ⟨k,kj,(r.range_iff z).mpr ⟨_,e⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
