import MorassTwoVisibleFork

/-! # Preservation of critical points at projected limits

The first induced branch has downward closed range, so ordinal
rigidity makes it inclusion. The second branch agrees below the
chosen point and sends it outside the entire source row.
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


namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ first_fixed (s : VisibleFork D U V H R x y i p g h z)
    (c : Cell_d E x w A) : Fixed_d w g := by
  obtain ⟨_,_,_,_,_,_,l,_⟩ := s.show_at
  have xt := ctx.terminal l.src.rect.left
  have yt := ctx.terminal l.src.rect.right
  obtain ⟨_,_,cy⟩ := ctx.cell yt
  have ag := ctx.ordered yt c cy (ctx.leg l)
  refine ag.fixed_of_initial Z (ctx.rows.2 _ xt _ _ c).1 ?_
  intro u v m t tv
  obtain ⟨uw,vw⟩ := ag.fn.bound_l m
  have tw := (ctx.rows.2 _ yt _ _ cy).1.transitive _ vw _ tv
  obtain ⟨_,ij,jh,_,a₀⟩ :=
    ctx.represent_after l.src.idx xt ((ctx.label_iff xt).mp ⟨_,_,c,uw⟩)
  obtain ⟨_,jk,kh,_,b₀⟩ := ctx.represent_after jh yt ((ctx.label_iff yt).mp ⟨_,_,cy,tw⟩)
  obtain ⟨_,a₁⟩ := ctx.later xt a₀ jk kh
  have ik := (ctx.ord.mem kh).transitive _ jk _ ij
  obtain ⟨_,_,_,_,_,_,_,_,g₀,_,_,_,ca,fix,_⟩ := ctx.display s ik kh
  obtain ⟨_,e,o⟩ := ctx.evaluate g₀ a₁ m
  have an := ctx.original g₀.src.rect.left
  have bn := ctx.original g₀.src.rect.right
  have aw := ctx.low.point an ca (ctx.source g₀.src.rect.left a₁)
  obtain rfl := ctx.low.value bn g₀.src.leg (fix _ aw) e
  have lt := (ctx.strict yt b₀ o).mpr tv
  have bw := (ctx.low.row an ca).1.transitive _ aw _ lt
  obtain ⟨_,b₁⟩ := ctx.point g₀.src.rect.left ⟨_,_,ca,bw⟩
  exact ⟨_,ctx.natural g₀ (fix _ bw) b₁ b₀⟩

theoremₛ split (s : VisibleFork D U V H R x y i p g h z) : Critical_d E x p := by
  obtain ⟨_,_,_,_,_,_,l,r,_,d,_⟩ := s.show_at
  have xt := ctx.terminal l.src.rect.left
  have yt := ctx.terminal l.src.rect.right
  obtain ⟨_,_,c⟩ := ctx.cell xt
  have inc := ctx.first_fixed s c
  have pw := ctx.rows.lab xt c ((ctx.label_iff xt).mpr (ctx.target_label xt d))
  refine ⟨_,_,_,_,_,s.next,c,pw,ctx.leg r,?_,s.high,?_⟩
  · intro t tp
    have tw := (ctx.rows.2 _ xt _ _ c).1.transitive _ pw _ tp
    obtain ⟨_,ij,jh,_,v⟩ :=
      ctx.represent_after l.src.idx xt ((ctx.label_iff xt).mp ⟨_,_,c,tw⟩)
    obtain ⟨_,_,_,_,_,_,_,_,g₀,h₀,pt,_,ca,f,k,_⟩ := ctx.display s ij jh
    have an := ctx.original g₀.src.rect.left
    have bn := ctx.original g₀.src.rect.right
    have b := ctx.low.point an ca (ctx.source g₀.src.rect.left v)
    obtain ⟨_,e,m⟩ := ctx.evaluate g₀ v (inc _ tw)
    obtain rfl := ctx.low.value bn g₀.src.leg (f _ b) e
    exact ctx.natural h₀ (k _ ((ctx.strict xt v pt).mpr tp)) v m
  intro zw
  obtain ⟨_,ij,jh,_,v⟩ :=
    ctx.represent_after l.src.idx xt ((ctx.label_iff xt).mp ⟨_,_,c,zw⟩)
  obtain ⟨_,_,_,_,_,_,_,_,g₀,_,_,o,ca,f,_,out⟩ := ctx.display s ij jh
  have b := ctx.low.point (ctx.original g₀.src.rect.left) ca (ctx.source g₀.src.rect.left v)
  obtain ⟨_,e,m⟩ := ctx.evaluate g₀ v (inc _ zw)
  obtain rfl := ctx.low.value (ctx.original g₀.src.rect.right) g₀.src.leg (f _ b) e
  exact out (ctx.injective yt m o ▸ b)

theoremₛ critical (a₀ : Edge_d V i a H x) (crit : Critical_d D a u)
    (pt : AtRow_d R x i u p) (s : M.SuccessorOf y x) (yt : M.mem y θ) :
    Critical_d E x p := by
  obtain ⟨_,ij,_,_,r⟩ := ctx.see_pair (ctx.terminal a₀) yt a₀.lt
  obtain ⟨_,c,h⟩ := ctx.critical_later a₀ r.left ij crit pt
  obtain ⟨_,_,_,d⟩ := ctx.split_at r s c h
  exact ctx.split d

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
