import MorassRowNumbers

/-! # Widths after selection

All lower widths are strictly below κ. The club of retained top
labels and regularity of the successor force the full top width.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

namespace Selection
variable (ctx : Selection Z ω κ θ d T A D)
include ctx

theoremₛ width (h : M.Domain) : ∃ w, RowWidth_d D h w := by
  obtainₛ X, read := ⟪β ∈ θ | rd_entry0_sat_l(h,β,D)⟫
  obtain ⟨w,f,o,g⟩ := number_subset Z ctx.ht.1 (show M.MemberSubset X θ from
    fun _ m => ((read _).mp m).1)
  exact ⟨w,X,f,fun _ => ⟨fun n => ((read _).mp n).2,
    fun m => (read _).mpr ⟨(ctx.raw m).2.1,m⟩⟩,o,g⟩

theoremₛ rank (m : Rd_entry_d h β D) : ∃ y, RankAt_d D h β y := by
  obtain ⟨_,p⟩ := ctx.width h
  exact p.of_label m

theoremₛ narrow (hk : M.mem h κ) (p : RowWidth_d D h w) : M.mem w κ := by
  obtain ⟨X,_,n,o,g⟩ := p
  obtain ⟨b,bk,bd⟩ := ctx.bounds h hk
  have sub : M.MemberSubset X b := fun _ m => bd _ (ctx.raw ((n _).mp m))
  exact numbered_small ctx.base ((few_mem Z bk).sub sub) o g

theoremₛ top_width : RowWidth_d D κ θ := by
  obtain ⟨w,X,f,n,o,g⟩ := ctx.width κ
  have sub : M.MemberSubset X θ := fun _ m => (ctx.raw ((n _).mp m)).2.1
  have le := numbered_below Z ctx.ht.1 sub o g
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o ctx.ht.1 with rfl|wt|tw
  · exact ⟨X,f,n,o,g⟩
  · obtain ⟨_,base⟩ := ctx.base.next ctx.ht
    have few : Few_d (pairs Z) θ X :=
      ⟨w,wt,f,fn0_function_l (ZF.modelsKP Z) g.function,g.injective⟩
    obtain ⟨b,bt,bd⟩ := base.bounded few
    obtain ⟨C,c,sm⟩ := ctx.club
    obtain ⟨β,t,m,a⟩ := (Square.club_iff.mpr c).2.1 _ bt
    have r := bd _ t ((n _).mpr (ctx.top_selected t (sm _ m)))
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((base.ord.mem bt).transitive _ r _ a)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (le _ tw)).elim

theoremₛ below_top (p : RankAt_d D h β y) : M.mem y θ := by
  obtain ⟨X,w,_,g,e⟩ := p
  have sub : M.MemberSubset X θ := fun _ m => (ctx.raw ((g.1 _).mp m)).2.1
  exact numbered_below Z ctx.ht.1 sub g.2.1 g.2.2 _ (g.2.2.function.bound_l e).2

theoremₛ widths : ∃ B, ∀ h, M.mem h κ → ∀ w, Rd_entry_d h w B ↔ RowWidth_d D h w := by
  let I := pairs Z
  obtainₛ B, _rel, read := ⟪h, w ∈ κ | RowWidth_d(D,h,w)⟫ using I
  exact ⟨B,fun _ hk _ => ⟨fun m => ((read _ _).mp m).2.2,
    fun n => (read _ _).mpr ⟨hk,ctx.narrow hk n,n⟩⟩⟩

end Selection

end InfinitaryCombinatorics.Jensen.Morass
