import MorassTwoSiteFill

/-! # Expanding a cofinal sequence to a continuous domain

Replacement on the least sites produces a single internal sequence of
tower pairs. Its entries at the original indices agree exactly with
the old pairs.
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

theoremₛ SiteClock.towers (ctx : SiteClock Z κ B P Γ H) (ok : M.IsOrdinal κ) :
    ∃ R, TowerChain Z κ R H ∧ ∀ l D U i x f, SiteAt_d P l D U i x f → Cell_d R i D U := by
  let I := pairs Z
  obtainₛ Y, _range, R, fn, read := ⟪k ∈ H ↦ z | ∃ D U,
    kpair_sat_l(z,D,U) ∧ SiteFill_d(P,k,D,U)⟫ using I
  case total =>
    intro k kh
    obtain ⟨D,U,p⟩ := ctx.fill kh
    obtain ⟨_,e⟩ := I.total D U
    exact ⟨_,D,U,e,p⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,e,p⟩ ⟨_,_,d,q⟩
    obtain ⟨rfl,rfl⟩ := p.eq q ctx.toSiteRun
    exact kpair_unique_l M Z.1 e d
  have forward {k D U} (kh : M.mem k H) (p : SiteFill_d P k D U) : Cell_d R k D U := by
    obtain ⟨_,v⟩ := I.total D U
    exact ⟨_,(read _ _).mpr ⟨kh,D,U,v,p⟩,v⟩
  have back {k D U} (u : Cell_d R k D U) : SiteFill_d P k D U := by
    obtain ⟨_,kz,m⟩ := u
    obtain ⟨_,_,_,n,p⟩ := (read _ _).mp kz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M m n
    exact p
  refine ⟨R,⟨⟨ctx.ord,fn.1,fn.2.1⟩,?_,?_⟩,?_⟩
  · intro k kh
    obtain ⟨_,_,p⟩ := ctx.fill kh
    exact ⟨_,_,forward kh p,p.tower ctx.toSiteRun ok⟩
  · intro _ _ kl _ _ _ _ _ x y
    exact (back x).keeps (back y) ctx.toSiteRun (.inr kl)
  intro _ _ _ _ _ _ p
  exact forward (ctx.inside p) ⟨_,_,_,_,ctx.first p,p,.inl rfl⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
