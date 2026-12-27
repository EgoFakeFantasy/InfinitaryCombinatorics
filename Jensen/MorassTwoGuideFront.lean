import MorassTwoMarkTransfer

/-! # The partial chart on a limit row

The domain is exactly the set of labels actually used. If old images
reflect the occurrence of marks, this remains true at the limit.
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

set_predicate UsedMarks_d / morassTwoUsedMarks_m (S G A) in M :=
  ⟪∀ z, z ∈ A ↔ ∃ i ∈ S, ∃ x, Cell_d(G,i,z,x)⟫

set_predicate GuideFront_d / morassTwoGuideFront_m (F θ S R G U A B) in M :=
  ⟪UsedMarks_d(S,G,A) ∧ (∃ w C, Cell_d(F,θ,w,C) ∧ Arrow_d(A,w,B)) ∧
    (∀ z y, rd_entry0_sat_l(z,y,B) ↔ MarkImage_d(G,U,z,y)) ∧
    (∀ i f, rd_entry0_sat_l(i,f,U) → ∀ x, ArrowGap_d(f,x) → ∃ z, Cell_d(G,i,z,x)) ∧
    (PullbackMarks_d(S,R,G) → ∀ i f, rd_entry0_sat_l(i,f,U) → ∀ z x y,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(z,y,B) → Cell_d(G,i,z,x))⟫

namespace CompletedTransport
variable (ctx : CompletedTransport Z D θ S R F J U) (guide : OrderGuide_d D S R α G)
include ctx guide

theoremₛ pullback (closed : PullbackMarks_d S R G) (d : Rd_entry_d i f U)
    (e : Rd_entry_d x y f) (image : MarkImage_d G U z y) : Cell_d G i z x := by
  obtain ⟨_,_,_,u,v,w⟩ := image
  obtain ⟨_,ks,ik,jk⟩ := ctx.high (ctx.last d).1 (ctx.last u).1
  obtain ⟨_,r⟩ := ctx.arrows.1 _ ks
  obtain ⟨_,p,t⟩ := ctx.lift_mark guide u v w ks jk r
  obtain ⟨_,a⟩ := ctx.pick (ctx.marked d) ks ik
  obtain ⟨_,b,s⟩ := ctx.front.mid ctx.tj (ctx.earlier_map (ctx.marked d) ks a)
    (ctx.last r) (ctx.last d) (ctx.arrows.2.2.2.1 _ _ _ _ _ a r d) e
  obtain rfl := ctx.front.uniq ctx.tj ⟨_,ctx.last r,s⟩ ⟨_,ctx.last r,t⟩
  exact closed _ (ctx.marked d) _ ks _ a _ _ _ b p

theoremₛ mark_front : ∃ A B, GuideFront_d F θ S R G U A B := by
  let I := pairs Z
  obtain ⟨w,_,c⟩ := ctx.front.cell ctx.tj
  obtainₛ A, read := ⟪z ∈ α | ∃ i ∈ S, ∃ x, Cell_d(G,i,z,x)⟫
  have used : UsedMarks_d S G A := by
    intro z
    refine (read z).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨_,m,_,p⟩ := a
    exact (guide.2.1 _ m _ _ p).1
  obtainₛ B, fn, run := ⟪z ∈ A ↦ y ∈ w | MarkImage_d(G,U,z,y)⟫ using I
  case total =>
    intro z za
    obtain ⟨i,is',x,p⟩ := (used z).mp za
    obtain ⟨_,d⟩ := ctx.arrows.1 _ is'
    obtain ⟨_,_,r,t⟩ := (guide.2.1 _ is' _ _ p).2
    have q := (ctx.keep _ (ctx.sub _ is') _ _).mpr r
    obtain ⟨_,e⟩ := ctx.front.get ctx.tj (ctx.last d) ⟨_,_,q,t⟩
    exact ⟨_,i,_,x,d,p,e⟩
  case unique => exact fun _ _ _ _ => ctx.image_unique guide
  case bound =>
    rintro _ _ _ ⟨_,_,_,d,_,e⟩
    exact ctx.front.point ctx.tj c (ctx.front.bounds ctx.tj (ctx.last d) e).2
  have graph z y : Rd_entry_d z y B ↔ MarkImage_d G U z y := by
    refine (run _ _).trans ⟨And.right,fun u => ⟨(used _).mpr ?_,u⟩⟩
    obtain ⟨i,_,x,d,p,_⟩ := u
    exact ⟨i,ctx.marked d,x,p⟩
  refine ⟨A,B,used,⟨_,_,c,fn0_of_function_l (ZF.modelsKP Z) fn,fun _ _ _ _ a b =>
    ctx.image_order guide ((graph _ _).mp a) ((graph _ _).mp b)⟩,graph,?_,?_⟩
  · intro i f d x gap
    obtain ⟨_,js,_,m,g⟩ := (ctx.gap_iff d).mp gap
    exact guide.2.2.2.2 _ (ctx.marked d) _ js _ m _ g
  exact fun h _ _ d _ _ _ e a => ctx.pullback guide h d e ((graph _ _).mp a)

end CompletedTransport

end InfinitaryCombinatorics.Jensen.MorassTwo
