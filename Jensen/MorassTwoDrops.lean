import MorassTwoFinalCut

/-! # Strict drops in an internal final segment

A minimum can only move down relative to the image of its previous
value. Any particular representative eventually lies strictly above a
minimum. This needs no sequence of external choices.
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


set_predicate Drops_d / morassTwoDrops_m (D U p B i u j) in M :=
  ⟪∃ v w, RowFloor_d(B,j,v) ∧ Rise_d(D,U,p,i,u,j,w) ∧ v ∈ w⟫

namespace FinalCut
variable (ctx : FinalCut Z D N U V H p B)
include ctx

theoremₛ label (h : InFinal_d B i u) (ix : Rd_entry_d i x p) : Label_d D x u := by
  obtain ⟨_,iy,l⟩ := ctx.site h
  exact ctx.path.eq iy ix ▸ l

theoremₛ interval (f : RowFloor_d B i u) (g : RowFloor_d B j v)
    (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (l : Leg_d U i j m) (t : Level_d m x y) : PointInterval_d m x u v := by
  have ul := ctx.label f.1 ix
  obtain ⟨z,_,e,_⟩ := (ctx.emb ix jy l t).fn.point (.inl rfl) t ul
  have step : Rise_d D U p i u j z := ⟨x,y,m,ix,jy,l,t,ul,e⟩
  refine ⟨⟨z,e,ctx.le g ((ctx.moves step).mp f.1)⟩,?_⟩
  intro w wu r wr
  obtain ⟨_,_,cell,uw⟩ := ul
  have wl : Label_d D x w :=
    ⟨_,_,cell,(ctx.low.row (ctx.inside ix) cell).1.transitive _ uw _ wu⟩
  have h : Rise_d D U p i w j r := ⟨x,y,m,ix,jy,l,t,wl,wr⟩
  have no := fun a => f.2 w wu ((ctx.moves h).mpr a)
  rcases ctx.compare (ctx.dest h) (ctx.site g.1) with eq|lt|lt
  · exact (no (eq.symm ▸ g.1)).elim
  · exact lt
  exact (no (ctx.upward g.1 (ctx.dest h) lt)).elim

theoremₛ drop (f : InFinal_d B i u) : ∃ j, M.mem j H ∧ Drops_d D U p B i u j := by
  obtain ⟨r,rb,a⟩ := f
  obtain ⟨s,sb,l⟩ := ctx.lower rb
  obtain ⟨_,_,b⟩ := (ctx.col sb).2.1
  obtain ⟨j,jh,ij,kj⟩ := higher Z ctx.lim (ctx.site_idx ((ctx.col rb).site a))
    (ctx.site_idx ((ctx.col sb).site b))
  obtain ⟨w,ir⟩ := ctx.later (ctx.col rb) a ij jh
  obtain ⟨t,is'⟩ := ctx.later (ctx.col sb) b kj jh
  have h : InFinal_d B j t := ⟨_,sb,is'⟩
  obtain ⟨v,fv⟩ := ctx.floor h
  have tw := (ctx.test (ctx.col sb) (ctx.col rb) is' ir).mp l
  exact ⟨j,jh,v,w,fv,ctx.forwards ij (((ctx.col rb).read a).mp ir),
    (ctx.le fv h).inside (ctx.ord_value (ctx.col rb) ir) tw⟩

theoremₛ first_drop (f : InFinal_d B i u) :
    ∃ k, M.mem k H ∧ Drops_d D U p B i u k ∧
      ∀ j, M.mem j k → ¬ Drops_d D U p B i u j := by
  obtainₛ X, read := ⟪j ∈ H | Drops_d(D,U,p,B,i,u,j)⟫
  obtain ⟨j,jh,q⟩ := ctx.drop f
  obtain ⟨k,t,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read j).mpr ⟨jh,q⟩⟩
  obtain ⟨kh,d⟩ := (read k).mp t
  exact ⟨k,kh,d,fun j jk e => min j
    ((read j).mpr ⟨ctx.lim.1.transitive _ kh _ jk,e⟩) jk⟩

end FinalCut

end InfinitaryCombinatorics.Jensen.MorassTwo
