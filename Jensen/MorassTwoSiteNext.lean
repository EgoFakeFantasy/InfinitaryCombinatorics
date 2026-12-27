import MorassTwoSiteChange

/-! # One new site fulfills the whole successor rule

The earlier index and the horizontal coordinate are read from
the last record. All other records enter through composition.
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

theoremₛ ChangeBridge_d.next (p₀ : ChangeBridge_d (pairs Z) κ D U i a x f β t F W k z s)
    (ok : M.IsOrdinal κ) (plan : OrdinalPlan_d κ Γ B) (hΓ : M.mem h Γ)
    (ctx : SiteRun Z κ B P h) (hl : M.SuccessorOf h l)
    (old : SiteAt_d P l D U i x f) (ci : Cell_d U i a A)
    (ch : Cell_d B h β C) (m : Map_d B l h t) :
    SiteRule_d (pairs Z) κ B D' U' i' x' f' P h F W k z s := by
  obtain ⟨ik,az,top,keep,pt,reset,mk,change⟩ := p₀
  have mid := (ctx.state old).1
  have lh := hl.predecessor_mem
  have root := keep.1.rooted mid.2.1 Z ok (mid.1.small ok) ok
  have last : SiteState_d (pairs Z) κ B h F W k z s :=
    ⟨top,root,pt,fun _ _ c => (plan.rows.eq hΓ ch c).1 ▸ mk⟩
  have link : SiteLink_d B l D U i x f h F W k z s := by
    obtain ⟨_,_,u,_⟩ := mid.1.top ci
    obtain ⟨_,_,_,_,_,hj,st,_⟩ := u
    exact ⟨ik,keep,fun _ _ c => (st.1.eq hj.predecessor_mem ci c).1 ▸ az,
      fun _ => reset,fun _ e => plan.unique hΓ m e ▸ change⟩
  refine ⟨last,⟨?_,?_⟩,fun empty => (empty _ lh).elim⟩
  · intro r rh E V j y g q
    rcases pred_cases Z hl rh with rfl|rl
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := old.eq q ctx.seq
      exact link
    exact (ctx.link q old rl).compose link ok plan hΓ rl lh (ctx.state q).1 mid last
  intro lim
  exact (Fine.no_succ Z lim hl).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
