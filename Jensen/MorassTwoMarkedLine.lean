import MorassTwoMarkedSites

/-! # Recovering each comparison square on the selected table

The action determined by the earlier pairwise witnesses is the
ordinary leg chosen in the horizontal transport. In particular
its old range bound is inherited.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

structure MarkLine (Z : M.Models ZF) (D N U H J P A δ S R : M.Domain) : Prop where
  up : UpperDiagram Z D N U H
  cone : MarkCone_d D N U H J P A δ
  tab : ShiftTable_d D N U P S R
  line : Transport Z D N S R

namespace MarkLine
variable (ctx : MarkLine Z D N U H J P A δ S R)
include ctx

theoremₛ mark (p₀ : MarkSite_d P A i x σ f b) : M.mem x S :=
  (ctx.tab.1 _).mpr ⟨i,p₀.1⟩

theoremₛ site (a : M.mem x S) : ∃ i σ f b, MarkSite_d P A i x σ f b := by
  obtain ⟨_,ix⟩ := (ctx.tab.1 _).mp a
  obtain ⟨_,_,_,p⟩ := ctx.cone.site ix
  exact ⟨_,_,_,_,p⟩

theoremₛ data (p₀ : MarkSite_d P A i x σ f b) :
    M.IsOrdinal σ ∧ RowMark_d D x σ f ∧ Arrow_d σ δ b :=
  ctx.cone.2.2.2.1 _ _ _ _ _ p₀

theoremₛ step (p₀ : MarkSite_d P A i x σ f b) (q₀ : MarkSite_d P A j y β g c)
    (v : Map_d R x y m) :
    ∃ t, Arrow_d σ β t ∧ Product_d t c b ∧ RangeBound_d D y m ∧ MarkChange_d t f g m := by
  have ij := (ctx.cone.1.1.strict p₀.1 q₀.1).mpr v.1
  have jh := ctx.cone.1.2.1 _ (ctx.cone.1.1.fn.bound_l q₀.1).1
  obtain ⟨_,a,l,_,h,u,s⟩ := ctx.cone.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ p₀ q₀ ij
  obtain rfl := h.unique (ctx.cone.shift.acts ctx.up ctx.tab p₀.1 q₀.1 v) ctx.up jh
  exact ⟨_,a,l,u,s⟩

theoremₛ later (p₀ : MarkSite_d P A i x σ f b) :
    ∃ j y β g c m, MarkSite_d P A j y β g c ∧ Map_d R x y m := by
  obtain ⟨_,l,xy⟩ := ctx.line.cofinal _ (ctx.line.sub _ (ctx.mark p₀))
  obtain ⟨_,m⟩ := ctx.line.pick (ctx.mark p₀) l xy
  obtain ⟨_,_,_,_,q⟩ := ctx.site l
  exact ⟨_,_,_,_,_,_,q,m⟩

theoremₛ bounds : RowBounds_d D S R := by
  intro x l
  obtain ⟨_,_,_,_,p⟩ := ctx.site l
  obtain ⟨_,_,_,_,_,_,q,m⟩ := ctx.later p
  obtain ⟨_,_,_,⟨_,lab,v⟩,_⟩ := ctx.step p q m
  exact ⟨_,ctx.mark q,_,_,m,lab,v⟩

end MarkLine

end InfinitaryCombinatorics.Jensen.MorassTwo
