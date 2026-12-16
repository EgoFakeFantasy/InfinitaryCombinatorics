import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Order

/-! Disjoint refinement of a Boolean cover. Well-order the alternatives
and assign each part to the first available one. -/
namespace InfinitaryCombinatorics.Forcing
open Cardinal
universe u
variable {B X : Type u} [CompleteBooleanAlgebra B]

theorem refine_cover (v : X → B) (total : (⨆ x, v x) = ⊤) :
    ∃ w ≤ v, (⨆ x, w x) = ⊤ ∧ ∀ x y, x ≠ y → w x ⊓ w y = ⊥ := by
  let previous (x : X) := ⨆ y, ⨆ _ : WellOrderingRel y x, v y
  let w x := v x ⊓ (previous x)ᶜ
  have dis {x y : X} (lt : WellOrderingRel x y) : w x ⊓ w y = ⊥ := by
    have l : w x ≤ previous y := inf_le_left.trans
      (le_iSup_of_le x (le_iSup_of_le lt le_rfl))
    exact bot_unique ((inf_le_inf l inf_le_right).trans inf_compl_eq_bot.le)
  refine ⟨w,fun _ => inf_le_left,?_,fun x y ne => ?_⟩
  · apply top_unique
    refine total.ge.trans (iSup_le fun x => ?_)
    induction x using WellOrderingRel.isWellOrder.wf.induction with
    | h x ih =>
      have l : previous x ≤ ⨆ y, w y := iSup_le fun y => iSup_le fun lt => ih y lt
      exact (sup_inf_inf_compl (x := v x) (y := previous x)).symm.le.trans
        (sup_le (inf_le_right.trans l) (le_iSup w x))
  · rcases lt_or_gt_of_ne (embeddingToCardinal.injective.ne ne) with lt | gt
    · exact dis lt
    · exact (inf_comm _ _).trans (dis gt)

end InfinitaryCombinatorics.Forcing
