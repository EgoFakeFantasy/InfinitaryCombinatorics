import MorassTwoGapCrossing
import MorassTwoJumpMinimum

/-! # A recorded support is a jump value in the projection

Project the actual right embedding at the recorded successor and follow
the ancestor of the target to the last row. Initial agreement identifies
the image of the critical point with the recorded support.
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

theoremₛ Right_d.level_gap (r : Right_d D a b c m)
    (em : Embedding_d D a b m) (level : LevelMap_d a b m f) (oa : M.IsOrdinal a) :
    ArrowGap_d f c := by
  refine ⟨a,level.entry em r.1 r.2.2.1.1,c,r.1,?_⟩
  intro u uc v hv
  have t := level.entry em (oa.transitive _ r.1 _ uc) (r.2.1.1 _ uc)
  exact level.arrow.eq t hv ▸ uc

theoremₛ GapRecord_d.terminal (rec' : GapRecord_d D U V H p z i e u)
    (ctx : LimitProjection Z D N U V H L θ) (anc : Ancestors_d V H z p) :
    ∃ f x c, Map_d V i H f ∧ Rd_entry_d i x p ∧ Rd_entry_d x z f ∧
      Rd_entry_d c e f ∧ Le_d c x ∧ ArrowGap_d f c := by
  obtain ⟨k,kh,a,A,b,C,c,x,y,m,_,ci,ck,l,r,ix,ky,xy,cx,⟨_,h,ce,xz⟩,_⟩ := rec'
  have ih := anc.1.idx ix
  have em := (ctx.up.row kh ck).map ci l
  have oa := ctx.up.ord ih ci
  obtain ⟨g,read⟩ := em.level_map Z oa (ctx.up.ord kh ck)
  have leg := (ctx.view.2.2 _ kh _ l.1 _ _ _ _ ci ck g).mpr ⟨m,l,read⟩
  obtain ⟨_,d,yz⟩ := anc.2 _ _ ky
  obtain ⟨f,n,mul⟩ := ctx.top.compose ctx.hl leg d
  obtain ⟨_,_,v,t⟩ := (ctx.along anc).coordinate ix
  obtain ⟨rfl,_⟩ := ctx.up.1.eq ih v ci
  have e' := mul _ _ _ (read.entry em t xy) yz
  have at_c : Rd_entry_d c e f := by
    rcases cx with rfl|lt
    · exact (ctx.top.value ctx.hl h xz ce) ▸ e'
    exact (ctx.top.agree ctx.hl h n xz e').2 _ lt _ ce
  obtain ⟨_,vi⟩ := ctx.view.2.1 _ ih _ _ ci
  obtain ⟨_,vk⟩ := ctx.view.2.1 _ kh _ _ ck
  obtain ⟨_,vh⟩ := ctx.last
  exact ⟨f,x,c,n,ix,e',at_c,cx,(r.level_gap em read oa).lift_first read.arrow
    (ctx.top.arrow ctx.hl vk vh d) (ctx.top.arrow ctx.hl vi vh n) (ctx.up.ord kh ck) mul⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
