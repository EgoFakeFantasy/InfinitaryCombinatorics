import InfinitaryCombinatorics.Forcing.CohenLocalization
import InfinitaryCombinatorics.Forcing.SplitNames
import InfinitaryCombinatorics.Invariants.Slaloms

/-!
# Comparing a function name with an old function

Raghavan, *Maximal almost disjoint families of functions*, Definition
26. Infinite agreement and eventual difference have complementary
values. We also use agreement values with more general relation names.
-/
namespace InfinitaryCombinatorics.Forcing.EDNames
open Invariants

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Infinite agreement with the check name for `f`. -/
noncomputable def agree (v : ℕ → ℕ → B) (f : ℕ → ℕ) :=
  infiniteValue (fun n => v n (f n))

theorem different_eq (v : ℕ → ℕ → B) (f : ℕ → ℕ) :
    tailValue different (checkName B f) v = (agree v f)ᶜ := by
  rw [tailValue,agree,infiniteValue,compl_iInf]
  refine iSup_congr fun k => ?_
  rw [compl_iSup]
  refine iInf_congr fun n => ?_
  rw [compl_iSup]
  refine iInf_congr fun hn => le_antisymm ?_ ?_
  · refine iInf_le_of_le (f n) (iInf_le_of_le (f n) (iInf_le_of_le
      (show ¬ different n (f n) (f n) by simp [different]) ?_))
    simp [checkName]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun eq => ?_
  have eq' : a = b := not_not.mp eq
  subst b
  by_cases ha : f n = a <;> simp [checkName,ha]

end InfinitaryCombinatorics.Forcing.EDNames
