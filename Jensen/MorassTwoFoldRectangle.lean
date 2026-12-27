import MorassTwoFoldPanels

/-! # Seeing an old row and the first new row together

Every old coordinate is eventually fixed. By factoring a common
terminal map we can arrange this and a prescribed lower bound at
one selected upper stage, without fixing the initial interval in advance.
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

namespace FoldLimit
variable (ctx : FoldLimit Z D N U V H L θ p J S R Q E)
include ctx

theoremₛ late_pair (an' : M.mem a N) (tn : M.mem t N) :
    ∃ i, M.mem i J ∧ ∃ x, Rd_entry_d i x p ∧ M.mem t x ∧ Rect_d V i a x H a N := by
  obtain ⟨_,cn⟩ := ctx.last
  obtain ⟨_,th⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,rect⟩ := Ancestors_d.common ctx.top ctx.hl ctx.lim th
    (z := a) (c := N) ⟨_,_,cn,ctx.target.transitive _ ctx.nt _ an'⟩ ⟨_,_,cn,ctx.nt⟩
  obtain ⟨_,bn,ab,tb⟩ := higher Z ctx.chain.line.lim an' tn
  obtain ⟨i,m,ji,x,ix,bx⟩ := ctx.higher_row rect.right.lt bn
  obtain ⟨_,_,_,r⟩ := ctx.top.rect_chain ctx.hl ji (ctx.chain.sub m) rect
  have ox := ctx.low.ord.mem (ctx.chain.col.inside ix)
  have ax := ox.transitive _ bx _ ab
  obtain rfl := ctx.top.uniq ctx.hl (ctx.fixed_old m ix ax) r.left
  obtain rfl := ctx.top.uniq ctx.hl (ctx.anc.2 _ _ ix) r.right
  exact ⟨i,m,_,ix,ox.transitive _ bx _ tb,r⟩

theoremₛ late_graph (leg : Leg_d E a N g) :
    ∃ i, M.mem i J ∧ ∃ x d, Rd_entry_d i x p ∧ PanelGraph_d D U V H Q a N i a x d g := by
  obtain ⟨_,_,_,_,s⟩ := (ctx.leg_iff ctx.nt).mp leg
  obtain ⟨i,m,ji,_,ix,ax⟩ := ctx.higher_row s.src.idx leg.1
  obtain ⟨_,_,_,q,_⟩ := ctx.advance s ji (ctx.chain.sub m)
  obtain rfl := ctx.top.uniq ctx.hl (ctx.fixed_old m ix ax) q.src.rect.left
  obtain rfl := ctx.top.uniq ctx.hl (ctx.anc.2 _ _ ix) q.src.rect.right
  exact ⟨i,m,_,_,ix,q⟩

theoremₛ old_value (m : M.mem i J) (ix : Rd_entry_d i x p)
    (ax : M.mem a x) (l : Label_d D a u) : AtRow_d Q a i u u := by
  obtain ⟨_,_,ci,b⟩ := ctx.smaller m ix ax
  obtain ⟨_,_,d,h⟩ := l
  obtain ⟨_,_,ca⟩ := ctx.get_row (ctx.lt (ctx.chain.sub m) ci b)
  exact ⟨_,_,ca,(ctx.old ctx.cols (ctx.chain.sub m) ci b d ca).2 _ ⟨_,_,d,h⟩⟩

end FoldLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
