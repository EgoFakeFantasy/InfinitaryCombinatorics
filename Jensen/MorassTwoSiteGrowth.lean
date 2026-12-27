import MorassTwoForestLaw

/-! # Changing the size bound without changing the tower

At the full κ limit, view the same pair of tables as an open tower under a
larger bound. Keep the smallness proofs below κ for later use.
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

theoremₛ light_above (u : Light_d (pairs Z) κ U j)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) : Light_d (pairs Z) θ U j := by
  intro v B c i ij
  obtain ⟨F,s,a,m,p⟩ := u _ _ c i ij
  exact ⟨F,s,a,ot.transitive _ kt _ m,p⟩

theoremₛ TowerAt_d.above (s : TowerAt_d (pairs Z) κ D U j)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) : TowerAt_d (pairs Z) θ D U j := by
  obtain ⟨N,H,a,⟨ak,na,low,n,oh,hj,u,c,b,l⟩,sp⟩ := s
  exact ⟨N,H,a,⟨ot.transitive _ kt _ ak,na,low,
    fun _ i _ _ e => ot.transitive _ kt _ (n _ i _ _ e),oh,hj,u,c,b,
    fun _ m => light_above (l _ m) ot kt⟩,sp⟩

theoremₛ ProperTables_d.openAbove (v : ProperTables_d (pairs Z) κ E T)
    (lim : M.IsLimitOrdinal κ) (ot : M.IsOrdinal θ) (kt : M.mem κ θ) :
    OpenTower_d (pairs Z) θ E κ T κ := by
  obtain ⟨d,n,u,sp,cof,l⟩ := v
  exact ⟨kt,lim,kt,lim,d,fun _ i _ _ e => ot.transitive _ kt _ (n _ i _ _ e),
    u,sp,cof,fun _ m => light_above (l _ m) ot kt⟩

theoremₛ SiteRun.above (ctx : SiteRun Z κ B P Γ)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) : SiteRun Z θ B P Γ := by
  refine ⟨ctx.seq,?_⟩
  intro h hg
  obtain ⟨D,U,i,x,f,e,⟨s,rt,p⟩,q⟩ := ctx.atSite _ hg
  have ok := ot.mem kt
  exact ⟨D,U,i,x,f,e,⟨s.above ot kt,
    (Keeps_d.ident D U i).1.rooted rt Z ok (s.small ok) ot,p⟩,q⟩

theoremₛ SiteIndex.above (ctx : SiteIndex Z κ B P Γ H E N T J Y)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) : SiteIndex Z θ B P Γ H E N T J Y :=
  ⟨⟨⟨ctx.toSiteRun.above ot kt,ctx.lim,ctx.height⟩,ot,ctx.lower,ctx.spans,ctx.cof,ctx.past⟩,
    ctx.selected,ctx.arrow,ctx.entry⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
