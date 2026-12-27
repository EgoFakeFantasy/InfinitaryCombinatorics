import InfinitaryCombinatorics.Constructible.MorassTwoPairRun
import InfinitaryCombinatorics.Constructible.MorassTwoAnchorStep

/-! # Building a tower around a horizontal map

Successors use the two actual moves. At a limit the ordinary
two-column construction already has the required composite by joint
coverage. One dependent choice recursion suffices for all the sites.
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

theoremₛ OrdinalPlan_d.anchor_run_late (plan : OrdinalPlan_d κ κ B)
    (base : Base Z ω κ) :
    ∃ a r P E T, PairSequence_d (pairs Z) κ B B a κ P ∧
      PairTable_d (pairs Z) κ κ B B P E T ∧ AnchorSites_d B a r P ∧
      LateSites_d B a r P := by
  obtain ⟨a,r,start⟩ := plan.anchor_start base
  have step (h P) (hk : M.mem h κ) (ctx : PairRun Z κ B B P h) (old : AnchorSites_d B a r P) :
      ∃ E V j y g w q, PairRule_d (pairs Z) κ B B a P h E V j y g w q ∧
        AnchorState_d B a r h E V j y g w q ∧ LateStep_d B a r P h E V j y w g := by
    by_cases ne : ∃ l, M.mem l h
    · rcases Fine.ordinal_step Z ctx.seq.1 ne with ⟨_,_,hl⟩|lim
      · exact ctx.anchor_next_late old base plan hk hl
      obtain ⟨_,_,ch⟩ := plan.rows.cell hk
      obtain ⟨E,V,j,y,g,w,q,t⟩ := ctx.limit_rule (a := a) base plan plan hk lim ch ch
      have fin : AnchorEnd Z κ κ B a r P h κ E V j y g w q :=
        ⟨base.ord,base.ord,plan,⟨h,ctx,fun _ m => m⟩,old,hk,t.1,t.2.1⟩
      exact ⟨_,_,_,_,_,_,_,t,fin.at_limit lim,LateStep_d.of_limit Z lim⟩
    have zero : ∀ t, ¬ M.mem t h := fun _ m => ne ⟨_,m⟩
    obtain ⟨_,_,_,_,_,_,_,c,s,v⟩ := start h hk zero
    exact ⟨_,_,_,_,_,_,_,⟨s,⟨fun _ m => (zero _ m).elim,
      fun lim => (ne lim.2.1).elim⟩,fun _ => c⟩,v,LateStep_d.of_zero zero⟩
  obtain ⟨_,seq,old,fresh⟩ := late_choice base base.ord step
  obtain ⟨_,_,tab⟩ := seq.run.tables base plan plan
  exact ⟨_,_,_,_,_,seq,tab,old,fresh⟩

theoremₛ OrdinalPlan_d.anchor_run (plan : OrdinalPlan_d κ κ B)
    (base : Base Z ω κ) :
    ∃ a r P E T, PairSequence_d (pairs Z) κ B B a κ P ∧
      PairTable_d (pairs Z) κ κ B B P E T ∧ AnchorSites_d B a r P := by
  obtain ⟨_,_,_,_,_,seq,tab,old,_⟩ := plan.anchor_run_late base
  exact ⟨_,_,_,_,_,seq,tab,old⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
