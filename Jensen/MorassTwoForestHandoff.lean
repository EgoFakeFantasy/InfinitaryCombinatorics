import MorassTwoForestCopies

/-! # Composing the comparisons on the selected branch

An incoming comparison factors through the chosen parent. Only its
predecessors are used to transport markings. The other sites remain
in the physical tables.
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

theoremₛ LastParent_d.convey (last : LastParent_d B h l t)
    (ctx : SiteRun Z κ B P h) (ok : M.IsOrdinal κ) (plan : ForestPlan_d κ Γ B)
    (hg : M.mem h Γ) (parent : SiteAt_d P l D U i x f)
    (top : TowerAt_d (pairs Z) κ F W k) (keep : Keeps_d D U i F W)
    (move : Change_d F W i x f k z s t)
    (src : SiteAt_d P r E V j y g) (m : Map_d B r h b) :
    Change_d F W j y g k z s b := by
  rcases last.2 _ _ m with rfl|rl
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := parent.eq src ctx.seq
    exact plan.unique hg last.1 m ▸ move
  have lg := plan.1.transitive _ hg _ last.1.1
  obtain ⟨_,w,mul⟩ := plan.factor hg m last.1 rl
  obtain ⟨_,_,cr⟩ := plan.rows.cell (plan.1.transitive _ hg _ m.1)
  obtain ⟨_,_,cl⟩ := plan.rows.cell lg
  obtain ⟨_,_,ch⟩ := plan.rows.cell hg
  have old := ctx.link src parent rl
  obtain ⟨_,_,_,d,_⟩ := ctx.tower parent
  obtain ⟨_,_,_,e,_⟩ := top
  have cp := keep.copies d
  have prev := (old.2.2.2.2 _ w).copy (d.upper ok) d.2.2.2.2.2.1.predecessor_mem cp.1 cp.2
  obtain ⟨_,_,c,ya⟩ := (ctx.state src).1.2.2.1
  obtain ⟨_,_,a,_⟩ := (ctx.tower src).top c
  have yn := (a.upper ok).low.down a.2.1.predecessor_mem ya
  have both := old.2.1.compose keep (ctx.tower parent) (.inr old.1)
  have mark := ((ctx.state src).1.2.2.2 _ _ cr).copy (both.copies a).1 yn
  exact prev.compose move (e.upper ok) e.2.2.2.2.2.1.predecessor_mem mark
    (ok.mem (plan.small lg cl)) (ok.mem (plan.small hg ch)) (plan.arrow lg cr cl w)
    (plan.arrow hg cl ch last.1) (plan.arrow hg cr ch m) mul

end InfinitaryCombinatorics.Jensen.MorassTwo
