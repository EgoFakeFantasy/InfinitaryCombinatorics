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

set_predicate ForestRecord_d / morassTwoForestRecord_m (B P E T) in M :=
  ⟪(∀ l D U i x f, SiteAt_d(P,l,D,U,i,x,f) →
      Keeps_d(D,U,i,E,T) ∧ Pt_d(T,i,x) ∧ ∀ σ A, Cell_d(B,l,σ,A) → RowMark_d(E,x,σ,f)) ∧
    ∀ l D U i x f h F V j y g t, SiteAt_d(P,l,D,U,i,x,f) → SiteAt_d(P,h,F,V,j,y,g) →
      Map_d(B,l,h,t) → Change_d(E,T,i,x,f,j,y,g,t)⟫

theoremₛ SiteRun.record (ctx : SiteRun Z κ B P Γ) (ok : M.IsOrdinal κ)
    (past : ∀ l D U i x f, SiteAt_d P l D U i x f → Keeps_d D U i E T) :
    ForestRecord_d B P E T := by
  constructor
  · intro _ _ _ _ _ _ p
    have cp := past _ _ _ _ _ _ p
    obtain ⟨s,_,⟨_,_,a,r⟩,mk⟩ := (ctx.state p).1
    obtain ⟨_,_,u,_⟩ := s.top a
    have xn := (u.upper ok).low.down u.2.1.predecessor_mem r
    exact ⟨cp,⟨_,_,(cp.1 _ (.inl rfl) _ _).mpr a,r⟩,fun _ _ c =>
      (mk _ _ c).copy (cp.copies u).1 xn⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ p q m
  obtain ⟨_,_,_,u,_⟩ := ctx.tower q
  have cp := (past _ _ _ _ _ _ q).copies u
  exact ((ctx.link p q m.1).2.2.2.2 _ m).copy (u.upper ok)
    u.2.2.2.2.2.1.predecessor_mem cp.1 cp.2

namespace SiteUnion
variable (ctx : SiteUnion Z κ B P Γ H E N T)
include ctx

theoremₛ mark (p : SiteAt_d P l D U i x f) (c : Cell_d B l σ A) :
    RowMark_d E x σ f :=
  ((ctx.record ctx.ok ctx.past).1 _ _ _ _ _ _ p).2.2 _ _ c

theoremₛ change (p : SiteAt_d P l D U i x f) (q : SiteAt_d P h F V j y g)
    (m : Map_d B l h t) : Change_d E T i x f j y g t :=
  (ctx.record ctx.ok ctx.past).2 _ _ _ _ _ _ _ _ _ _ _ _ _ p q m

theoremₛ preserve (p : SiteAt_d P l D U i x f) (low : Copies_d N E F)
    (up : Copies_d H T W) : Keeps_d D U i F W := by
  have q := ctx.keeps p
  refine ⟨fun _ m _ _ => (up _ (m.inside ctx.ord (ctx.inside p)) _ _).trans (q.1 _ m _ _),?_⟩
  intro a A c
  have an := ctx.cof.1 _ (ctx.inside p) _ _ ((q.1 _ (.inl rfl) _ _).mpr c)
  exact fun _ m _ _ => (low _ (m.inside ctx.lower an) _ _).trans (q.2 _ _ c _ m _ _)

end SiteUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
