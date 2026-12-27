import MorassTwoRealizes

/-! # The point map of every terminal code is the column rank

At a strict level, the final left extension acts identically.
Factor through a later panel, then use invariance of the column
rank under the old leg. No choice of terminal representative is needed.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ terminal_point (ci : Cell_d U i a B) (s : Edge_d V i x H y)
    (xa : M.mem x a) (t : Terminal_d F U A H θ i a m) (h : Level_d m x y)
    (lab : Label_d F x u) (pt : Point_d m x u v) : AtRow_d R y i u v := by
  obtain ⟨em,j,jh,_,_,_,d,z,p,b,g,r,cj,piece,bnd,ac,_,w,q⟩ := t
  have aj := ctx.inside_target s.lt ci
  obtain ⟨l,e,pr⟩ := bnd.prolong ctx.front (ctx.inside_target jh cj) (ctx.front.ord.mem aj)
  obtain ⟨_,cut⟩ := ctx.old_piece jh piece
  obtain ⟨c,_,xc,_⟩ := bnd.2.1.fn.level (.inr xa)
  obtain ⟨k,lab',uk,_⟩ := bnd.2.1.fn.point (.inr xa) xc lab
  have cd := bnd.2.1.lt xa xc
  obtain ⟨y',_,cy⟩ := cut.segment (.inr cd)
  have sec := (cut.level (.inr cd)).mpr cy
  have yz := piece.2.2.2.lt cd sec
  have fix : FixedBelow_d F z g := by
    rcases ac.2 with ⟨rfl,_⟩|⟨_,left⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ piece.1).elim
    exact left.2.1
  have fin := w.1 _ _ _ (.inr cd) sec (fix.1 _ yz)
  obtain rfl := em.level_eq (.inr xa) h (q.1 _ _ _ (.inr xa) xc fin)
  have old := (ctx.previous_label (ctx.former s)).mp (ctx.cp.back.label (ctx.lt s.lt ci xa) lab)
  obtain ⟨v',row⟩ := ctx.point s old
  have rise := ctx.follow s (cut.edge cy) e (pr.1 _ xa _ xc) row (pr.2.1 _ _ _ (.inr xa) lab uk)
  have ck := ctx.cp.back.label (ctx.former_mem (cut.edge cy)) lab'
  have kv := (cut.points cy ck).mpr rise
  have yl := piece.2.2.2.label (.inr cd) sec lab' kv
  have rv := w.2.1 _ _ _ _ _ (.inr cd) lab' sec kv (fix.2.1 _ yz _ yl)
  have mv := q.2.1 _ _ _ _ _ (.inr xa) lab xc uk rv
  exact em.point_eq (.inr xa) lab mv pt ▸ row

theoremₛ terminal_iff (ci : Cell_d U i a B) (s : Edge_d V i x H y)
    (xa : M.mem x a) (t : Terminal_d F U A H θ i a m) (h : Level_d m x y)
    (lab : Label_d F x u) : Point_d m x u v ↔ AtRow_d R y i u v := by
  refine ⟨ctx.terminal_point ci s xa t h lab,fun r => ?_⟩
  obtain ⟨_,_,l,_⟩ := t.1.fn.point (.inr xa) h lab
  exact ctx.value (ctx.terminal s) (ctx.terminal_point ci s xa t h lab l) r ▸ l

end PanelRow

end InfinitaryCombinatorics.Jensen.MorassTwo
