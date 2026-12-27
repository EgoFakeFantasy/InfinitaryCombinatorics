import MorassTwoMarkedComparisons

/-! # One arrow through all the earlier entrances

Compose any designated entrance with its terminal comparison.
Commutativity makes the resulting graph independent of the
starting mark, even if there is no largest mark.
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

set_predicate CommonProduct_d / morassTwoCommonProduct_m (Q U t) in M :=
  ⟪∀ a s f, rd_entry0_sat_l(a,s,Q) → rd_entry0_sat_l(a,f,U) → Product_d(s,f,t)⟫

structure Assembled (Z : M.Models ZF) (D θ i X Q S R F J U : M.Domain) : Prop
    extends Comparisons Z D θ i X Q S R where
  out : CompletedTransport Z D θ S R F J U

namespace Assembled
variable (ctx : Assembled Z D θ i X Q S R F J U)
include ctx

theoremₛ at_row (p : Rd_entry_d a s Q) : ∃ f, Rd_entry_d a f U :=
  ctx.out.arrows.1 _ (ctx.mark p)

theoremₛ factor (p : Rd_entry_d a s Q) (q : Rd_entry_d b r Q) (ab : M.mem a b)
    (u : Rd_entry_d a f U) (v : Rd_entry_d b g U) :
    ∃ h, GrowingMap D i X a b s r h ∧ Product_d h g f := by
  obtain ⟨_,m⟩ := ctx.comparison p q ab
  exact ⟨_,(ctx.read p q).mp m,ctx.out.arrows.2.2.2.1 _ _ _ _ _ m v u⟩

theoremₛ product (p : Rd_entry_d a s Q) (u : Rd_entry_d a f U)
    (m : Product_d s f t) : CommonProduct_d Q U t := by
  intro b r g q v
  rcases ctx.ord.compare_eq_l Z.1 (ctx.at_mark p).1 (ctx.at_mark q).1 with rfl|ab|ba
  · obtain rfl := ctx.single p q
    obtain rfl := ctx.out.arrows.2.2.1 _ _ _ u v
    exact m
  · obtain ⟨_,h,k⟩ := ctx.factor p q ab u v
    intro x y z xy yz
    obtain ⟨_,xd,dy⟩ := ctx.mid (ctx.at_mark q).1 h.src h.leg h.dst h.mul xy
    exact m _ _ _ xd (k _ _ _ dy yz)
  obtain ⟨_,h,k⟩ := ctx.factor q p ba v u
  intro x y z xy yz
  obtain ⟨_,yd,dz⟩ := ctx.out.front.mid ctx.out.tj (ctx.out.keep.leg (ctx.at_mark p).1 h.leg)
    (ctx.out.last u) (ctx.out.last v) k yz
  exact m _ _ _ (h.mul _ _ _ xy yd) dz

theoremₛ common : ∃ t, Map_d F i θ t ∧ CommonProduct_d Q U t := by
  obtain ⟨_,lt⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,p⟩ := ctx.high _ lt
  obtain ⟨_,d⟩ := ctx.at_row p
  obtain ⟨at',m,_⟩ := ctx.at_mark p
  obtain ⟨_,w,v⟩ := ctx.out.front.compose ctx.out.tj (ctx.out.keep.leg at' m) (ctx.out.last d)
  exact ⟨_,w,ctx.product p d v⟩

end Assembled

end InfinitaryCombinatorics.Jensen.MorassTwo
