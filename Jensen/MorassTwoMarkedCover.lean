import MorassTwoMarkedGuide

/-! # Every abstract gap already occurs on a proper transition

Read a separating ordinal at a common later site. Its preimage
there still separates the two sides since the comparison into the
common order is strictly increasing. This works at countable cofinality.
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

namespace MarkLine
variable (ctx : MarkLine Z D N U H J P A δ S R)
include ctx

theoremₛ higher_label (p₀ : MarkSite_d P A i x σ f b) (zd : M.mem z δ) :
    ∃ j y β g c m l, MarkSite_d P A j y β g c ∧ Map_d R x y m ∧ Rd_entry_d l z c := by
  obtain ⟨_,_,_,_,_,_,q,dz⟩ := ctx.cone.2.2.2.2.2 _ zd
  have a := ctx.mark p₀
  have u := ctx.mark q
  obtain ⟨_,v,r,s⟩ := ctx.line.high (ctx.line.sub _ a) (ctx.line.sub _ u)
  obtain ⟨_,m⟩ := ctx.line.pick a v r
  obtain ⟨_,n⟩ := ctx.line.pick u v s
  obtain ⟨_,_,_,_,h⟩ := ctx.site v
  obtain ⟨_,at',mul,_⟩ := ctx.step q h n
  obtain ⟨_,dl⟩ := at'.get ((ctx.data q).2.2.fn.bound_l dz).1
  obtain ⟨_,lz⟩ := (ctx.data h).2.2.get (at'.fn.bound_l dl).2
  obtain rfl := (ctx.data q).2.2.eq dz (mul _ _ _ dl lz)
  exact ⟨_,_,_,_,_,_,_,h,m,lz⟩

theoremₛ earlier_gap (od : M.IsOrdinal δ) (p₀ : MarkSite_d P A i x σ f b)
    (du : Rd_entry_d d u f) (gap : ArrowGap_d b d) :
    ∃ y, M.mem y S ∧ ∃ m, Map_d R x y m ∧ ArrowGap_d m u := by
  have ab := (ctx.data p₀).2.2
  obtain ⟨_,dw,_,zw,lo⟩ := gap
  have zd := od.transitive _ (ab.fn.bound_l dw).2 _ zw
  obtain ⟨_,_,_,_,_,_,l,q,m,lz⟩ := ctx.higher_label p₀ zd
  obtain ⟨_,at',mul,_,step⟩ := ctx.step p₀ q m
  have ac := (ctx.data q).2.2
  obtain ⟨_,de⟩ := at'.get (ab.fn.bound_l dw).1
  obtain ⟨_,ew⟩ := ac.get (at'.fn.bound_l de).2
  obtain rfl := ab.eq dw (mul _ _ _ de ew)
  refine ⟨_,ctx.mark q,_,m,step.2.2.1 _ _ du ⟨_,de,l,(ac.strict lz ew).mpr zw,?_⟩⟩
  intro a ad v av
  obtain ⟨_,vr⟩ := ac.get (at'.fn.bound_l av).2
  exact (ac.strict vr lz).mpr (lo _ ad _ (mul _ _ _ av vr))

end MarkLine

end InfinitaryCombinatorics.Jensen.MorassTwo
