import MorassTwoGuideRider

/-! # Transporting ordinal labels to a completed row

A label can first appear anywhere along the chain. Its image on the
last row is independent of the occurrence chosen to compute it.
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

set_predicate MarkImage_d / morassTwoMarkImage_m (G U z y) in M :=
  ⟪∃ i f x, rd_entry0_sat_l(i,f,U) ∧ Cell_d(G,i,z,x) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate PullbackMarks_d / morassTwoPullbackMarks_m (S R G) in M :=
  ⟪∀ i ∈ S, ∀ j ∈ S, ∀ f, Map_d(R,i,j,f) → ∀ z x y, rd_entry0_sat_l(x,y,f) →
    Cell_d(G,j,z,y) → Cell_d(G,i,z,x)⟫

theoremₛ OrderGuide_d.unique (guide : OrderGuide_d D S R α G)
    (ctx : Transport Z D θ S R) (a : M.mem i S)
    (p : Cell_d G i z x) (q : Cell_d G i z y) : x = y := by
  have it := ctx.sub _ a
  obtain ⟨_,_,c⟩ := ctx.cell it
  obtain ⟨m,b⟩ := guide.2.1 _ a _ _ p
  have d := (guide.2.1 _ a _ _ q).2
  have no := (show Le_d z z from .inl rfl).not_lt Z (guide.1.mem m)
  rcases (ctx.row it c).1.compare_eq_l Z.1 (ctx.point it c b) (ctx.point it c d) with e|e|e
  · exact e
  · exact (no ((guide.2.2.1 _ a _ _ _ _ p q).mpr e)).elim
  exact (no ((guide.2.2.1 _ a _ _ _ _ q p).mpr e)).elim

namespace CompletedTransport
variable (ctx : CompletedTransport Z D θ S R F J U) (guide : OrderGuide_d D S R α G)
include ctx guide

theoremₛ lift_mark (d : Rd_entry_d i f U) (c : Cell_d G i z x) (e : Rd_entry_d x y f)
    (js : M.mem j S) (ij : M.mem i j) (a : Rd_entry_d j g U) :
    ∃ t, Cell_d G j z t ∧ Rd_entry_d t y g := by
  have is' := ctx.marked d
  obtain ⟨_,m⟩ := ctx.pick is' js ij
  obtain ⟨t,b,h⟩ := ctx.front.mid ctx.tj (ctx.earlier_map is' js m) (ctx.last a) (ctx.last d)
    (ctx.arrows.2.2.2.1 _ _ _ _ _ m a d) e
  exact ⟨t,guide.2.2.2.1 _ is' _ js _ m _ _ _ c b,h⟩

theoremₛ common_marks (a : MarkImage_d G U z x) (b : MarkImage_d G U l y) :
    ∃ k f r t, Rd_entry_d k f U ∧ Cell_d G k z r ∧ Cell_d G k l t ∧
      Rd_entry_d r x f ∧ Rd_entry_d t y f := by
  obtain ⟨_,_,_,d,c,e⟩ := a
  obtain ⟨_,_,_,u,v,w⟩ := b
  obtain ⟨k,ks,ik,jk⟩ := ctx.high (ctx.last d).1 (ctx.last u).1
  obtain ⟨_,f⟩ := ctx.arrows.1 _ ks
  obtain ⟨_,p,px⟩ := ctx.lift_mark guide d c e ks ik f
  obtain ⟨_,q,qy⟩ := ctx.lift_mark guide u v w ks jk f
  exact ⟨k,_,_,_,f,p,q,px,qy⟩

theoremₛ image_order (a : MarkImage_d G U z x) (b : MarkImage_d G U l y) :
    M.mem z l ↔ M.mem x y := by
  obtain ⟨_,_,_,_,f,p,q,r,t⟩ := ctx.common_marks guide a b
  exact (guide.2.2.1 _ (ctx.marked f) _ _ _ _ p q).trans (ctx.front.strict ctx.tj (ctx.last f) r t)

theoremₛ image_unique (a : MarkImage_d G U z x) (b : MarkImage_d G U z y) : x = y := by
  obtain ⟨_,_,_,_,f,p,q,r,t⟩ := ctx.common_marks guide a b
  obtain rfl := guide.unique ctx.toTransport (ctx.marked f) p q
  exact ctx.front.value ctx.tj (ctx.last f) r t

end CompletedTransport

end InfinitaryCombinatorics.Jensen.MorassTwo
