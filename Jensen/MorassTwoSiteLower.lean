import MorassTwoSiteUpper

/-! # Cofinality of the marked coordinates

The union need not be continuous in its widths. Each later mark lies
strictly beyond the full width at any earlier site, so the selected
lower coordinates are cofinal nonetheless.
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

theoremₛ point (p : SiteAt_d P l D U i x f) : Pt_d T i x := by
  obtain ⟨_,_,c,r⟩ := (ctx.state p).1.2.2.1
  exact ⟨_,_,((ctx.keeps p).1 _ (.inl rfl) _ _).mpr c,r⟩

theoremₛ below (p : SiteAt_d P l D U i x f) : M.mem x N := by
  obtain ⟨_,_,c,r⟩ := ctx.point p
  exact ctx.lower.transitive _ (ctx.cof.1 _ (ctx.inside p) _ _ c) _ r

theoremₛ increasing (p : SiteAt_d P l D U i x f) (q : SiteAt_d P h F V j y g)
    (lh : M.mem l h) : M.mem x y := by
  obtain ⟨_,_,c,r⟩ := (ctx.state p).1.2.2.1
  exact (ctx.lower.mem (ctx.below q)).transitive _ ((ctx.link p q lh).2.2.1 _ _ c) _ r

theoremₛ order (p : SiteAt_d P l D U i x f) (q : SiteAt_d P h F V j y g) :
    M.mem i j ↔ M.mem x y := by
  rw [← ctx.strict p q]
  refine ⟨ctx.increasing p q,?_⟩
  intro xy
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases ctx.seq.1.compare_eq_l Z.1 (p.index ctx.seq) (q.index ctx.seq) with rfl|lh|hl
  · obtain ⟨_,_,_,rfl,_⟩ := p.eq q ctx.seq
    exact (ir _ xy).elim
  · exact lh
  exact (ir _ ((ctx.lower.mem (ctx.below q)).transitive _ xy _ (ctx.increasing q p hl))).elim

theoremₛ higher (zn : M.mem z N) :
    ∃ l D U i x f, SiteAt_d P l D U i x f ∧ M.mem z x := by
  obtain ⟨k,kh,_,_,c,za⟩ := ctx.cof.2 _ zn
  obtain ⟨l,lg,_,_,i,_,_,p,ki⟩ := (ctx.height _).mp kh
  obtain ⟨_,hg,lh⟩ := ctx.lim.2.2 _ lg
  obtain ⟨_,_,_,_,_,q,_⟩ := ctx.atSite _ hg
  obtain ⟨_,_,ci⟩ := (ctx.tower p).last
  have ab := (ctx.spans _ (ctx.inside p) _ ki _ _ _ _ c
    (((ctx.keeps p).1 _ (.inl rfl) _ _).mpr ci)).1
  have oy := ctx.lower.mem (ctx.below q)
  exact ⟨_,_,_,_,_,_,q,oy.transitive _ (oy.transitive _
    ((ctx.link p q lh).2.2.1 _ _ ci) _ ab) _ za⟩

end SiteUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
