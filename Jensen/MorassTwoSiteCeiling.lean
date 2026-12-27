import MorassTwoSiteClockBound

/-! # The first site reaching a given upper stage

A run may skip physical levels. The canonical ceiling chooses the
first site at or above each level without choosing a tower from an
external collection. At the level of a site it returns that very site.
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

set_predicate ReachesLevel_d / morassTwoReachesLevel_m (P k l) in M :=
  ⟪∃ D U i x f, SiteAt_d(P,l,D,U,i,x,f) ∧ Le_d(k,i)⟫

set_predicate FirstSite_d / morassTwoFirstSite_m (P k l) in M :=
  ⟪ReachesLevel_d(P,k,l) ∧ ∀ r ∈ l, ¬ ReachesLevel_d(P,k,r)⟫

theoremₛ FirstSite_d.mono (p₀ : FirstSite_d P k l) (q₀ : FirstSite_d P j h)
    (ctx : SiteRun Z κ B P Γ) (kj : Le_d k j) : Le_d l h := by
  obtain ⟨_,_,_,_,_,p,_⟩ := p₀.1
  obtain ⟨_,_,_,_,_,q,r⟩ := q₀.1
  rcases ctx.seq.1.compare_eq_l Z.1 (p.index ctx.seq) (q.index ctx.seq) with e|a|b
  · exact .inl e
  · exact .inr a
  exact (p₀.2 h b ⟨_,_,_,_,_,q,kj.trans r (ctx.tower q).ord⟩).elim

theoremₛ FirstSite_d.unique (p₀ : FirstSite_d P k l) (q₀ : FirstSite_d P k h)
    (ctx : SiteRun Z κ B P Γ) : l = h := by
  rcases p₀.mono q₀ ctx (.inl rfl) with e|a
  · exact e
  exact (q₀.2 _ a p₀.1).elim

theoremₛ SiteRun.first (ctx : SiteRun Z κ B P Γ) (p₀ : SiteAt_d P l D U i x f) :
    FirstSite_d P i l := by
  refine ⟨⟨_,_,_,_,_,p₀,.inl rfl⟩,?_⟩
  rintro r rl ⟨_,_,_,_,_,q,ij⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i (ij.inside (ctx.tower p₀).ord (ctx.link q p₀ rl).1)

theoremₛ SiteClock.ceiling (ctx : SiteClock Z κ B P Γ H) (kh : M.mem k H) :
    ∃ l, FirstSite_d P k l := by
  obtainₛ X, read := ⟪l ∈ Γ | ReachesLevel_d(P,k,l)⟫
  obtain ⟨l,lg,_,_,_,_,_,p,ki⟩ := (ctx.height _).mp kh
  obtain ⟨h,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨l,(read _).mpr ⟨lg,_,_,_,_,_,p,.inr ki⟩⟩
  obtain ⟨hg,v⟩ := (read _).mp m
  exact ⟨h,v,fun r rh q => min _ ((read _).mpr ⟨ctx.seq.1.transitive _ hg _ rh,q⟩) rh⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
