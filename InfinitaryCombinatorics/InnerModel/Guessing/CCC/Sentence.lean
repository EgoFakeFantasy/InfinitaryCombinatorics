import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalForce

/-! # The ccc preservation theorems in the original proof calculus

Every positive condition forces the asserted failure with the five
ground check names. The statement on G holds in ZFC. For Pr, the
meeting formula suffices, and follows from the inclusion formula.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v

theoremₛ not_g_preservation_derives : Derives ZFC forcesNotG := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (forcesLocal_iff (ZFC.models_zf_l C) false).mpr
    (forces_local C false (fun h => (Bool.false_ne_true h).elim))

/-- Only the single meeting instance at χ occurs in the hypothesis. -/
theoremₛ local_not_pr_preservation_derives : Derives ZFC forcesPrAt := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (forcesPrAt_iff (ZFC.models_zf_l C)).mpr
  intro w χ μ ν d params meet bad
  exact forces_local_at C true params ⟨meet,bad⟩

theoremₛ meeting_not_pr_preservation_derives :
    Derives ZFC (implication meeting forcesNotPr) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,meeting_iff (ZFC.models_zf_l C)]
  intro law
  exact (forcesLocal_iff (ZFC.models_zf_l C) true).mpr (forces_local C true (fun _ => law))

theoremₛ not_pr_preservation_derives :
    Derives ZFC (implication inclusion forcesNotPr) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  intro law
  have meet := (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_meeting_derives) law
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C meeting_not_pr_preservation_derives) meet

theoremₛ countable_not_pr_preservation_derives :
    Derives ZFC (implication countableFormula forcesNotPr) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  intro law
  have meet := (implication_iff _ _).mp (FirstOrderSemantics.sound_l C countable_meeting_derives) law
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C meeting_not_pr_preservation_derives) meet

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
