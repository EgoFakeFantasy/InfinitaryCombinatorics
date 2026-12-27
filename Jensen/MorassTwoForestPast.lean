import MorassTwoForestTable

/-! # Continuation after a short branching construction

A short run can end either at a successor site or immediately before
a limit vertex is requested. Close the open tables continuously in the
second case. In both cases the common tables extend to all stages
below κ, retaining every prescribed comparison.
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

namespace SiteRun
variable (ctx : SiteRun Z κ B P Γ)
include ctx

theoremₛ through (base : Base Z ω κ) (gk : M.mem Γ κ) :
    ∃ E T, ProperTables_d (pairs Z) κ E T ∧
      ∀ l D U i x f, SiteAt_d P l D U i x f → Keeps_d D U i E T := by
  by_cases ne : ∃ l, M.mem l Γ
  · rcases Fine.ordinal_step Z ctx.seq.1 ne with ⟨p,pg,hp⟩|lim
    · obtain ⟨_,_,_,_,_,q,_⟩ := ctx.atSite _ pg
      obtain ⟨_,_,v,keep,_⟩ := (ctx.tower q).extend base κ
      refine ⟨_,_,v,?_⟩
      intro _ _ _ _ _ _ r
      obtain ⟨ij,a⟩ := ctx.before r q ((Le_d.pred Z hp).mp (r.index ctx.seq))
      exact a.compose keep (ctx.tower q) ij
    obtain ⟨_,clock,_⟩ := ctx.clock base.ord lim
    obtain ⟨_,_,_,op,u⟩ := clock.short base gk
    obtain ⟨_,_,_,_,low,⟨_,add⟩,_,sp,t⟩ := op.close base
    have top : TowerAt_d (pairs Z) κ _ _ _ := ⟨_,_,_,t,sp⟩
    obtain ⟨_,_,v,keep,_⟩ := top.extend base κ
    refine ⟨_,_,v,?_⟩
    intro _ _ _ _ _ _ r
    exact (u.preserve r (low.copy Z u.lower).same add.1).compose keep top (.inr (u.inside r))
  obtain ⟨_,_,v,_⟩ := long_towers base κ
  exact ⟨_,_,v,fun _ _ _ _ _ _ r => (ne ⟨_,r.index ctx.seq⟩).elim⟩

theoremₛ forest (base : Base Z ω κ) (sub : M.MemberSubset Γ κ) :
    ∃ E T, ForestTable_d (pairs Z) κ Γ B P E T := by
  rcases Le_d.of_sub Z ctx.seq.1 base.ord sub with rfl|gk
  · exact ctx.endpoints base
  obtain ⟨_,_,v,past⟩ := ctx.through base gk
  refine ⟨_,_,v,ctx.record base.ord past,?_⟩
  rintro rfl
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ gk).elim

end SiteRun

end InfinitaryCombinatorics.Jensen.MorassTwo
