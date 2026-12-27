import MorassTwoSiteGather

/-! # The root and cofinal bottom moves in a site union

The reset following each marked stage persists in the union. Only
the successor of that site in the abstract order is needed to read it.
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

namespace SiteUnion
variable (ctx : SiteUnion Z κ B P Γ H E N T)
include ctx

theoremₛ keeps (p : SiteAt_d P l D U i x f) : Keeps_d D U i E T :=
  ctx.past _ _ _ _ _ _ p

theoremₛ root : Rooted_d T H := by
  obtain ⟨_,lh⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,_,p,s,_⟩ := ctx.atSite _ lh
  exact (ctx.keeps p).1.rooted s.2.1 Z ctx.ok (s.1.small ctx.ok) ctx.ord

theoremₛ moves : BottomMoves_d T H := by
  intro k kh
  obtain ⟨l,lg,_,_,i,_,_,p,ki⟩ := (ctx.height _).mp kh
  obtain ⟨h,oh,hl⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ctx.seq.1.mem lg)
  obtain ⟨_,ng,ln⟩ := ctx.lim.2.2 _ lg
  have hg := (Le_d.succ_le Z hl oh (ctx.seq.1.mem ng) ln).inside ctx.seq.1 ng
  obtain ⟨_,_,j,_,_,q,_⟩ := ctx.atSite _ hg
  have step := ctx.link p q hl.predecessor_mem
  obtain ⟨r,rj,m⟩ := step.2.2.2.1 hl
  obtain ⟨_,_,_,s,_⟩ := ctx.tower q
  have jn := s.2.2.2.2.2.1.predecessor_mem
  have on' := s.2.2.2.2.1
  exact ⟨i,ctx.inside p,ki,r,ctx.ord.transitive _ (ctx.inside q) _ rj,
    m.copy ((ctx.keeps q).copies s).2 (on'.transitive _ jn _ step.1)
      (on'.transitive _ jn _ rj)⟩

end SiteUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
