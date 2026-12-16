import InfinitaryCombinatorics.PCF.EscapeGate

/-!
# Compatibility of ownerwise divergence with arbitrary extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

theorem SplitLaw.project_le (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) : J.Le (U.pushforward π) := by
  intro A hA
  have ha : ((J.fubini D).pushforward π).Small A := by rw [w.project]; exact hA
  exact hle _ ha

/-- A bound chosen separately inside each fibre can be lifted to U
when the height beats every owner-dependent threshold. Only inclusion
of the gated product in U is asserted. -/
theorem SplitLaw.escape_le (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hz : U.Eventually Z)
    (hg : ∀ M : I → ℕ, U.Eventually fun x => M (π x) < g x) :
    ((U.pushforward π).fubini (fun j => escapeGate (D j) g Z)).Le U := by
  classical
  intro A hA
  let P (j) := (escapeGate (D j) g Z).Small A
  have hP : U.Eventually fun x => P (π x) := hA
  have ht : ∀ j, P j → ∃ m, (D j).Eventually fun x => m < g x → x ∈ Z → ¬ A x :=
    fun _ h => h
  choose! M hM using ht
  have hh : U.Eventually fun x => P (π x) → M (π x) < g x → x ∈ Z → ¬ A x := by
    apply hle
    apply J.eventually_mono w.large
    intro j hj
    by_cases hp : P j
    · apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) (hM j hp))
      intro x h
      rw [h.1]
      exact fun _ => h.2
    · apply (D j).eventually_mono (w.cells j hj)
      intro x h
      rw [h]
      exact fun h' => (hp h').elim
  exact U.subset_small (U.eventually_and hh
    (U.eventually_and hP (U.eventually_and (hg M) hz))) fun _ ha h =>
      h.1 h.2.1 h.2.2.1 h.2.2.2 ha

end InfinitaryCombinatorics.PCF
