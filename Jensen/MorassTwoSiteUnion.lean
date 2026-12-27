import MorassTwoSiteIndex

/-! # Marked transitions survive the union

Each label is read at its own stage. For a comparison take the later
of its two stages, which already sees the full horizontal action.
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

theoremₛ mark (p : SiteAt_d P l D U i x f) (c : Cell_d B l σ A) :
    RowMark_d E x σ f := by
  obtain ⟨_,_,a,r⟩ := (ctx.state p).1.2.2.1
  obtain ⟨_,_,s,_⟩ := (ctx.tower p).top a
  have xn := (s.upper ctx.ok).low.down s.2.1.predecessor_mem r
  exact ((ctx.state p).1.2.2.2 _ _ c).copy ((ctx.keeps p).copies s).1 xn

theoremₛ change (p : SiteAt_d P l D U i x f) (q : SiteAt_d P h F V j y g)
    (m : Map_d B l h t) : Change_d E T i x f j y g t := by
  obtain ⟨_,_,_,s,_⟩ := ctx.tower q
  have copy := (ctx.keeps q).copies s
  exact ((ctx.link p q m.1).2.2.2.2 _ m).copy (s.upper ctx.ok)
    s.2.2.2.2.2.1.predecessor_mem copy.1 copy.2

theoremₛ preserve (p : SiteAt_d P l D U i x f) (low : Copies_d N E F)
    (up : Copies_d H T W) : Keeps_d D U i F W := by
  have q := ctx.keeps p
  refine ⟨fun _ m _ _ => (up _ (m.inside ctx.ord (ctx.inside p)) _ _).trans (q.1 _ m _ _),?_⟩
  intro a A c
  have an := ctx.cof.1 _ (ctx.inside p) _ _ ((q.1 _ (.inl rfl) _ _).mpr c)
  exact fun _ m _ _ => (low _ (m.inside ctx.lower an) _ _).trans (q.2 _ _ c _ m _ _)

end SiteUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
