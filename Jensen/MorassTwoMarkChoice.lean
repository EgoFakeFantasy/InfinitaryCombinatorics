import MorassTwoMarkCut

/-! # Prescribed marks and canonical choices in between

For a target position that already has a mark use its image
under the actual arrow. For all other positions use the common
slot indexed by that position and its next marked cut.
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

set_predicate ChosenMark_d / morassTwoChosenMark_m (u w α m f t z y) in M :=
  ⟪(∃ i x, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,z,t) ∧ rd_entry0_sat_l(x,y,m)) ∨
    ∃ x, MarkCut_d(u,f,t,z,x) ∧ SlotValue_d(w,α,m,x,z,y)⟫

structure Placing (Z : M.Models ZF) (σ u β f t w α m : M.Domain) : Prop
    extends MarkSpan Z σ u β f t where
  ow : M.IsOrdinal w
  ba : M.MemberSubset β α
  roomy : Roomy_d u w α m
  fits : FitsMarks_d m f t

namespace Placing
variable (ctx : Placing Z σ u β f t w α m)
include ctx

theoremₛ pick (zb : M.mem z β) : ∃ y, ChosenMark_d u w α m f t z y := by
  by_cases yes : ∃ i, Rd_entry_d i z t
  · obtain ⟨i,e⟩ := yes
    obtain ⟨_,p⟩ := ctx.old.get (ctx.new.fn.bound_l e).1
    obtain ⟨_,q⟩ := ctx.roomy.1.get (ctx.old.fn.bound_l p).2
    exact ⟨_,.inl ⟨_,_,p,e,q⟩⟩
  obtain ⟨x,p⟩ := ctx.cut zb (fun i e => yes ⟨i,e⟩)
  obtain ⟨_,q⟩ := ctx.roomy.slot Z (ctx.available p zb ctx.fits) (ctx.ba _ zb)
  exact ⟨_,.inr ⟨x,p,q⟩⟩

theoremₛ value_mem (p : ChosenMark_d u w α m f t z y) : M.mem y w := by
  rcases p with ⟨_,_,_,_,e⟩|⟨_,_,q⟩
  · exact (ctx.roomy.1.fn.bound_l e).2
  exact q.1.mem

theoremₛ single (zb : M.mem z β)
    (p : ChosenMark_d u w α m f t z y) (q : ChosenMark_d u w α m f t z d) : y = d := by
  rcases p with ⟨_,_,a,b,c⟩|⟨_,g,h⟩ <;> rcases q with ⟨_,_,e,i,j⟩|⟨_,k,l⟩
  · obtain rfl := ctx.new.inj Z ctx.os b i
    obtain rfl := ctx.old.eq a e
    exact ctx.roomy.1.eq c j
  · exact (k.1 _ b).elim
  · exact (g.1 _ i).elim
  obtain rfl := ctx.unique g k zb
  exact h.eq l Z ctx.ow

end Placing

end InfinitaryCombinatorics.Jensen.MorassTwo
