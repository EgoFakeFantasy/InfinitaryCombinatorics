import InfinitaryCombinatorics.PCF.EscapeProduct

/-!
# Honest inner products at almost all owners
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

/-- Improper gated fibres disappear under the actual projected ideal;
no disintegration of the extension is needed. -/
theorem SplitLaw.escape_split (w : SplitLaw J D E π)
    (hu : U.IsProper) (hle : (J.fubini D).Le U) (hz : U.Eventually Z)
    (hg : ∀ M : I → ℕ, U.Eventually fun x => M (π x) < g x) :
    SplitLaw (U.pushforward π) (fun j => escapeGate (D j) g Z)
      {j | j ∈ E ∧ (escapeGate (D j) g Z).IsProper} π := by
  let F (j) := escapeGate (D j) g Z
  have hc (j) (hj : j ∈ E) : (F j).Eventually fun x => π x = j :=
    escapeGate_le _ _ _ _ (w.cells j hj)
  have he : (U.pushforward π).Eventually E := w.project_le hle _ w.large
  refine ⟨hu.pushforward π, (U.pushforward π).eventually_and he ?_,
    fun _ h => h.2, fun j h => hc j h.1⟩
  change U.Small fun x => ¬(F (π x)).IsProper
  apply w.escape_le hle hz hg
  change (U.pushforward π).Eventually fun j => (F j).Small fun x => ¬(F (π x)).IsProper
  apply (U.pushforward π).eventually_mono he
  intro j hj
  by_cases hp : (F j).IsProper
  · apply (F j).subset_small (hc j hj)
    intro x hx h
    rw [h] at hx
    exact hx hp
  · have hall : (F j).Small (fun _ => True) := not_not.mp hp
    exact (F j).subset_small hall fun _ _ => trivial

end InfinitaryCombinatorics.PCF
