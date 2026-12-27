import InfinitaryCombinatorics.Constructible.MorassTwoAnchorStart
import MorassTwoLateChoice

/-! # One simultaneous step for the two marked columns

The upper mark used to choose the cuts can be discarded once the
gaps have opened. The new upper mark comes from the horizontal map
itself and the old window still controls both coordinates.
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

theoremₛ PairRun.anchor_next_late (ctx : PairRun Z κ B B P h)
    (anchor : AnchorSites_d B a r P) (base : Base Z ω κ)
    (plan : OrdinalPlan_d κ κ B) (hk : M.mem h κ) (hl : M.SuccessorOf h l) :
    ∃ E V j y g w q, PairRule_d (pairs Z) κ B B a P h E V j y g w q ∧
      AnchorState_d B a r h E V j y g w q ∧ LateStep_d B a r P h E V j y w g := by
  have lh := hl.predecessor_mem
  have lk := base.ord.transitive _ hk _ lh
  obtain ⟨_,_,ch⟩ := plan.rows.cell hk
  obtain ⟨_,_,cl⟩ := plan.rows.cell lk
  obtain ⟨_,s⟩ := plan.leg hk lh
  obtain ⟨D,U,i,_,_,_,_,site,v,_⟩ := ctx.atPair _ lh
  obtain ⟨_,anch,fe,_⟩ := anchor _ _ _ _ _ _ _ _ site
  obtain ⟨_,_,ci,za⟩ := v.2.2.1
  obtain ⟨_,_,src,_⟩ := v.1.1.top ci
  have root := (Keeps_d.ident D U i).1.rooted v.1.2.1 Z base.ord
    (v.1.1.small base.ord) src.2.2.2.2.1
  have old := v.1.2.2.2 _ _ cl
  have high := v.2.2.2 _ _ cl
  have xa := (base.ord.mem src.1).transitive _ za _ v.2.1
  obtain ⟨_,_,gk,t,all⟩ := src.open_every_input base root xa old
  have os := base.ord.mem (plan.small lk cl)
  have as' := plan.arrow hk cl ch s
  obtain ⟨_,_,_,_,_,_,_,step,win,_,_,_,first,last⟩ :=
    src.twin_window_stages base root v.2.1 za os os (plan.small hk ch) gk old high as' t
  obtain ⟨_,_,_,top,keep,_,_,new,_⟩ := id step
  obtain ⟨_,_,_,dst,_⟩ := top
  have cp := (keep.copies src).1
  have low := (src.upper base.ord).low
  have zn := low.down src.2.1.predecessor_mem za
  obtain ⟨_,carry,gaps,fresh⟩ := first.opens_after (dst.upper base.ord) dst.2.2.2.2.2.1.predecessor_mem
    (cp.leg zn anch.1) (old.copy cp (low.down zn v.2.1)) new as' fe last all
  obtain ⟨_,u⟩ := step.anchor_step base.ord plan hk ctx hl site ci cl ch s win anch fe carry gaps
  have src' := anch.copy (src.upper base.ord) src.2.2.2.2.2.1.predecessor_mem
    zn cp (keep.copies src).2
  have an' := src'.advance (dst.upper base.ord) dst.2.2.2.2.2.1.predecessor_mem carry
  exact ⟨_,_,_,_,_,_,_,u.1,u.2,LateStep_d.of_predecessor plan hk ctx hl s site an' fresh⟩

theoremₛ PairRun.anchor_next (ctx : PairRun Z κ B B P h)
    (anchor : AnchorSites_d B a r P) (base : Base Z ω κ)
    (plan : OrdinalPlan_d κ κ B) (hk : M.mem h κ) (hl : M.SuccessorOf h l) :
    ∃ E V j y g w q, PairRule_d (pairs Z) κ B B a P h E V j y g w q ∧
      AnchorState_d B a r h E V j y g w q := by
  obtain ⟨_,_,_,_,_,_,_,v,w,_⟩ := ctx.anchor_next_late anchor base plan hk hl
  exact ⟨_,_,_,_,_,_,_,v,w⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
