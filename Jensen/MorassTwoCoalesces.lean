import MorassTwoAlong

/-! # Identifying point representatives at a later index

Equality in the direct limit is witnessed at one strictly later
index. The two input points can be at unrelated stages. Each
equivalence class is a partial function, with domain a final segment.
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


set_predicate Coalesces_d / morassTwoCoalesces_m (D U p i u j v) in M :=
  ⟪∃ k w, Rise_d(D,U,p,i,u,k,w) ∧ Rise_d(D,U,p,j,v,k,w)⟫

theoremₛ Coalesces_d.symm (h : Coalesces_d D U p i u j v) :
    Coalesces_d D U p j v i u := by
  obtain ⟨k,w,l,r⟩ := h
  exact ⟨k,w,r,l⟩

theoremₛ Coalesces_d.src (h : Coalesces_d D U p i u j v) :
    FibrePoint_d D p i u := by
  obtain ⟨_,_,l,_⟩ := h
  exact l.src

namespace Along
variable (ctx : Along Z D N U V H p)
include ctx

theoremₛ same (h : FibrePoint_d D p i u) : Coalesces_d D U p i u i u := by
  obtain ⟨_,jh,ij⟩ := ctx.lim.2.2 _ (ctx.site_idx h)
  obtain ⟨v,m⟩ := ctx.rise h ij jh
  exact ⟨_,v,m,m⟩

theoremₛ after (h : Rise_d D U p i u j v) : Coalesces_d D U p i u j v := by
  obtain ⟨_,kh,jk⟩ := ctx.lim.2.2 _ (ctx.site_idx (ctx.dest h))
  obtain ⟨w,m⟩ := ctx.rise (ctx.dest h) jk kh
  exact ⟨_,w,ctx.compose h m,m⟩

theoremₛ trans (h : Coalesces_d D U p i u j v) (t : Coalesces_d D U p j v k w) :
    Coalesces_d D U p i u k w := by
  obtain ⟨a,b,x,y⟩ := h
  obtain ⟨c,d,z,r⟩ := t
  obtain ⟨l,lh,al,cl⟩ :=
    higher Z ctx.lim (ctx.site_idx (ctx.dest y)) (ctx.site_idx (ctx.dest z))
  obtain ⟨s,m⟩ := ctx.rise (ctx.dest y) al lh
  obtain ⟨_,n⟩ := ctx.rise (ctx.dest z) cl lh
  obtain rfl := ctx.rise_eq (ctx.compose y m) (ctx.compose z n)
  exact ⟨l,s,ctx.compose x m,ctx.compose r n⟩

theoremₛ single (t : Coalesces_d D U p i u i v) : u = v := by
  obtain ⟨_,_,a,b⟩ := t
  rcases ctx.compare a.src b.src with eq|l|l
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.rise_lt a b l)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.rise_lt b a l)).elim

theoremₛ forwards (ij : M.mem i j) (h : Coalesces_d D U p i u j v) :
    Rise_d D U p i u j v := by
  obtain ⟨_,r⟩ := ctx.rise h.src ij (ctx.site_idx h.symm.src)
  exact ctx.single (ctx.trans (ctx.after r).symm h) ▸ r

end Along

end InfinitaryCombinatorics.Jensen.MorassTwo
