import MorassTwoForestHandoff

/-! # Opening a new branch from any saved marking

The reset occurs after the most recent physical stage. The prescribed
change starts at the parent, possibly much earlier. The link to an
unrelated vertex records only order, preservation and separation.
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

theoremₛ ChangeBridge_d.fork (step : ChangeBridge_d (pairs Z) κ E V j b x f β t F W k z s)
    (ok : M.IsOrdinal κ) (plan : ForestPlan_d κ Γ B) (hg : M.mem h Γ)
    (ctx : SiteRun Z κ B P h) (hp : M.SuccessorOf h p)
    (latest : SiteAt_d P p E V j y g) (cj : Cell_d V j b A)
    (parent : SiteAt_d P l D U i x f) (ch : Cell_d B h β C) (last : LastParent_d B h l t) :
    SiteRule_d (pairs Z) κ B D' U' i' x' f' P h F W k z s := by
  obtain ⟨jk,bz,top,keep,pt,reset,mk,change⟩ := step
  have mid := (ctx.state latest).1
  have root := keep.1.rooted mid.2.1 Z ok (mid.1.small ok) ok
  have now : SiteState_d (pairs Z) κ B h F W k z s :=
    ⟨top,root,pt,fun _ _ c => (plan.rows.eq hg ch c).1 ▸ mk⟩
  obtain ⟨ij,old⟩ := ctx.before parent latest ((Le_d.pred Z hp).mp last.1.1)
  have saved := old.compose keep mid.1 ij
  obtain ⟨_,_,ci,xa⟩ := (ctx.state parent).1.2.2.1
  obtain ⟨_,_,_,u,sp⟩ := id top
  have move := change.wait (u.upper ok) sp u.2.2.2.2.2.1.predecessor_mem ij
    ⟨_,_,(saved.1 _ (.inl rfl) _ _).mpr ci,xa⟩
  refine ⟨now,⟨?_,fun lim => (Fine.no_succ Z lim hp).elim⟩,
    fun empty => (empty _ hp.predecessor_mem).elim⟩
  intro r rh R S a d e q
  obtain ⟨aj,cop⟩ := ctx.before q latest ((Le_d.pred Z hp).mp rh)
  refine ⟨aj.inside top.ord jk,cop.compose keep mid.1 aj,?_,?_,
    fun _ => last.convey ctx ok plan hg parent top saved move q⟩
  · intro _ _ c
    exact (mid.1.mono aj ((cop.1 _ (.inl rfl) _ _).mpr c) cj).inside
      (ok.mem (now.label ok)) bz
  intro hr
  have rp := (Le_d.pred Z hp).mp hr.predecessor_mem
  have pr := (Le_d.pred Z hr).mp hp.predecessor_mem
  obtain rfl := rp.antisymm Z (ctx.seq.1.mem hp.predecessor_mem) pr
  obtain ⟨_,_,rfl,_⟩ := latest.eq q ctx.seq
  exact reset

end InfinitaryCombinatorics.Jensen.MorassTwo
