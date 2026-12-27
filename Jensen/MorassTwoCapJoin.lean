import MorassTwoCapRefine

/-! # Common final arrows at arbitrary limits

Join the ordinary arrows first, then retain both endpoint labels
under a further refinement of their common upper arrow. Pull the
labels back along that arrow. The same argument gives a factor
above any prescribed earlier stage.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ pull (jh : M.mem j H) (ci : Cell_d V i a A) (cj : Cell_d V j b B)
    (p : Map_d V i j f) (outer : Capped Z D N b c g c n) (last : Capped Z D N a c h w o)
    (mul : Product_d f g h) (s : SeesCap M b c g w) :
    ∃ m, Leg_d U i j m ∧ Vertical_d D a m n o := by
  obtain ⟨_,e⟩ := s
  obtain ⟨_,l,v⟩ := ctx.put jh ci cj p
    (last.cap.pull Z outer.oa outer.ob (ctx.st.arrow jh ci cj p) outer.cap.1 mul e)
  exact ⟨_,l,v.vertical outer last mul e⟩

theoremₛ join (top₀ : CapLimit Z V H k c C) (ci : Cell_d V i a A)
    (l : Leg_d U i k m) (r : Leg_d U i k n) : Join_d D U i k a m n := by
  have kh := top₀.kh
  have ck := top₀.cell
  obtain ⟨_,_,p,d⟩ := ctx.read kh ci ck l
  obtain ⟨_,_,q,e⟩ := ctx.read kh ci ck r
  obtain ⟨_,_,_,_,common,u,v,up,vq⟩ := lower_join ctx.st kh top₀.lim p q
  obtain ⟨_,_,_,_,_,cj,s,t,st,x,y⟩ := top₀.adjoin_two common d.cap.2.1 e.cap.2.1
  have jh := ctx.st.down kh t.1
  obtain ⟨_,h,w⟩ := ctx.put_full kh cj ck t
  obtain ⟨_,f,mul⟩ := cap_refine ctx.st jh u s up st
  obtain ⟨_,g,prod⟩ := cap_refine ctx.st jh v s vq st
  obtain ⟨_,a₀,b₀⟩ := ctx.pull jh ci cj f w d mul x
  obtain ⟨_,a₁,b₁⟩ := ctx.pull jh ci cj g w e prod y
  exact ⟨_,t.1,f.1,_,_,_,h,a₀,a₁,b₀,b₁⟩

theoremₛ later (top₀ : CapLimit Z V H k c C) (ci : Cell_d V i a A)
    (ij : M.mem i j) (jk : M.mem j k) (l : Leg_d U i k m) :
    ∃ r, M.mem r k ∧ M.mem j r ∧ ∃ p q, Leg_d U i r p ∧ Leg_d U r k q ∧ Vertical_d D a p q m := by
  have kh := top₀.kh
  have ck := top₀.cell
  obtain ⟨_,_,p,d⟩ := ctx.read kh ci ck l
  obtain ⟨_,_,u,v,e⟩ := ctx.st.factor kh ij jk p
  obtain ⟨_,_,_,_,_,cr,s,t,st,x⟩ := top₀.adjoin v d.cap.2.1
  have rh := ctx.st.down kh t.1
  obtain ⟨_,h,w⟩ := ctx.put_full kh cr ck t
  obtain ⟨_,f,mul⟩ := cap_refine ctx.st rh u s e st
  obtain ⟨_,a₀,b₀⟩ := ctx.pull rh ci cr f w d mul x
  exact ⟨_,t.1,s.1,_,_,a₀,h,b₀⟩

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
