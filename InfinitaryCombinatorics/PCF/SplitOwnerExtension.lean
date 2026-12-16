import InfinitaryCombinatorics.PCF.CommonFrechetReturn
import InfinitaryCombinatorics.PCF.ReflectedTerminalCover
import InfinitaryCombinatorics.PCF.GeneratorReadoutTest

/-!
# Every refinement of a split sum of inner ultra laws is induced by its projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- Inner maximality is essential here. No maximality of the
refinement or the outer ideal is required. -/
theorem SplitLaw.ultra_refinement {I X : Type u} {L : Ideal I} {K : Ideal X}
    {D : I → Ideal X} {A : Set I} {π : X → I}
    (w : SplitLaw L D A π) (hv : ∀ j ∈ A, (D j).IsUltrafilterDual)
    (hle : (L.fubini D).Le K) :
    L.Le (K.pushforward π) ∧ K = (K.pushforward π).fubini D := by
  classical
  refine ⟨?_,?_⟩
  · rw [← w.project]
    exact Ideal.pushforward_mono hle π
  apply Ideal.ext
  intro P
  have he : (L.fubini D).Eventually (fun x => P x ↔ ¬ (D (π x)).Small P) := by
    apply (Ideal.fubini_eventually_iff L D _).mpr
    apply L.eventually_mono w.large
    intro j hj
    by_cases h : (D j).Small P
    · have ht : (D j).Eventually (fun x => ¬ P x) :=
        (D j).subset_small h (fun _ hx => not_not.mp hx)
      apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) ht)
      intro x hx
      rw [hx.1]
      exact iff_of_false hx.2 (not_not.mpr h)
    · have ht : (D j).Eventually P := ((hv j hj).small_or_compl_small _).resolve_left h
      apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) ht)
      intro x hx
      rw [hx.1]
      exact iff_of_true hx.2 h
  change K.Small P ↔ K.Small (fun x => ¬ (D (π x)).Small P)
  constructor
  · intro h
    apply K.subset_small (K.union_small h (hle _ he))
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn hiff => hn (hiff.mpr hx)
  intro h
  apply K.subset_small (K.union_small h (hle _ he))
  intro x hx
  exact or_iff_not_imp_left.mpr fun hn hiff => hn (hiff.mp hx)

end InfinitaryCombinatorics.PCF
