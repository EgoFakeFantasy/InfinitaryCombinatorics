import MorassTwoSiteCeiling

/-! # Filling in the intermediate towers

The diagrams chosen by the ceiling need only be read through the
requested stage. Monotonicity of the ceiling gives a compatible tower
at every earlier index, including the skipped indices.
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

set_predicate SiteFill_d / morassTwoSiteFill_m (P k D U) in M :=
  ⟪∃ l i x f, FirstSite_d(P,k,l) ∧ SiteAt_d(P,l,D,U,i,x,f) ∧ Le_d(k,i)⟫

theoremₛ SiteFill_d.eq (p : SiteFill_d P k D U) (q : SiteFill_d P k E V)
    (ctx : SiteRun Z κ B P Γ) : D = E ∧ U = V := by
  obtain ⟨_,_,_,_,a,e,_⟩ := p
  obtain ⟨_,_,_,_,b,t,_⟩ := q
  obtain rfl := a.unique b ctx
  have v := e.eq t ctx.seq
  exact ⟨v.1,v.2.1⟩

theoremₛ SiteFill_d.tower (p : SiteFill_d P k D U)
    (ctx : SiteRun Z κ B P Γ) (ok : M.IsOrdinal κ) : TowerAt_d (pairs Z) κ D U k := by
  obtain ⟨_,_,_,_,_,e,m⟩ := p
  exact (ctx.tower e).prefix m ok

theoremₛ SiteFill_d.keeps (p : SiteFill_d P k D U) (q : SiteFill_d P j E V)
    (ctx : SiteRun Z κ B P Γ) (kj : Le_d k j) : Keeps_d D U k E V := by
  obtain ⟨_,_,_,_,a,e,m⟩ := p
  obtain ⟨_,_,_,_,b,t,_⟩ := q
  rcases a.mono b ctx kj with rfl|l
  · obtain ⟨rfl,rfl,_⟩ := e.eq t ctx.seq
    exact Keeps_d.ident _ _ _
  exact (Keeps_d.ident _ _ _).compose (ctx.link e t l).2.1 (ctx.tower e) m

theoremₛ SiteClock.fill (ctx : SiteClock Z κ B P Γ H) (kh : M.mem k H) :
    ∃ D U, SiteFill_d P k D U := by
  obtain ⟨l,a⟩ := ctx.ceiling kh
  obtain ⟨_,_,_,_,_,e,m⟩ := a.1
  exact ⟨_,_,l,_,_,_,a,e,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
