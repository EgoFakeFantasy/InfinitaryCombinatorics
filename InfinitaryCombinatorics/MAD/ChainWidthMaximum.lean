import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.MAD.WidthLoss
import InfinitaryCombinatorics.MAD.PositiveExhaustion

/-!
# Active traces and maximum traces of a decreasing sequence

An active trace is detected by an ultrafilter containing the levels.
A maximum trace requires a stronger condition. For finite blocks it
is exactly the uniform bound on eventual width loss.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set
variable {J : SetIdeal ℕ} {A C : ℕ → Set ℕ} {T : Set ℕ}

/-- The ultrafilter must extend the dual of J and contain T and all
levels simultaneously. It need not be a P-point. -/
theorem traceActive_chainPIdeal_iff_ultra (dec : Antitone A) (hj : Admissible J)
    (hp : PositivePseudointersections J) :
    TraceActive (chainPIdeal A) J T ↔
      ∃ U : SetIdeal ℕ, U.IsUltrafilterDual ∧ PcfProject.Ideal.Le J U ∧
        T ∈ dual U ∧ ∀ n, A n ∈ dual U := by
  constructor
  · rintro ⟨E,he,pos⟩
    obtain ⟨U,ul,le,mem⟩ := (positive_iff_ultra J _).mp pos
    refine ⟨U,ul,le,(dual U).sets_of_superset mem inter_subset_right,?_⟩
    intro n
    have small := le _ (hj.finite_small ((chainPIdeal_small A _).mp he n))
    rw [mem_dual] at mem ⊢
    apply U.subset_small (U.union_small mem small)
    exact fun _ h => or_iff_not_imp_left.mpr fun m => ⟨(not_not.mp m).1,h⟩
  rintro ⟨U,ul,le,t,all⟩
  apply (traceActive_chainPIdeal_iff dec hj hp).mpr
  exact fun n => (positive_iff_ultra _ _).mpr ⟨U,ul,le,(dual U).inter_sets t (all n)⟩

/-- The threshold and the width bound are both fixed before the later
level is given. Only the finite initial segment of blocks may vary. -/
theorem hasTraceMaximum_blockWidth_iff (dec : Antitone A)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite) :
    HasTraceMaximum (chainPIdeal A) (blockWidth C) T ↔ WidthLoss A C T := by
  rw [widthLoss_iff dec hc hl]
  by_cases proper : (blockWidth C).IsProper
  · exact hasTraceMaximum_chainPIdeal_iff dec (blockWidth_admissible proper)
      (blockWidth_fsigma hc).positivePseudointersections
  have top : (blockWidth C).Small (fun _ => True) := not_not.mp proper
  have all (s : Set ℕ) : AlmostIncluded (blockWidth C) s ∅ :=
    (blockWidth C).subset_small top fun _ _ => trivial
  exact iff_of_true ⟨∅,empty_subset _,(chainPIdeal A).empty_small,fun E _ => all (E ∩ T)⟩
    ⟨∅,empty_subset _,(chainPIdeal A).empty_small,0,all (T ∩ A 0)⟩

end InfinitaryCombinatorics.SetIdeal
