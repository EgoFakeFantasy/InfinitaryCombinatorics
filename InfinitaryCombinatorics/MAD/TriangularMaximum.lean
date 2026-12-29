import InfinitaryCombinatorics.MAD.ChainWidthMaximum
import InfinitaryCombinatorics.MAD.TriangularLoss

/-!
# An active trace without a maximum

Every ultrafilter avoiding the bounded-width ideal contains every
tail of the triangular array. Nevertheless no pseudointersection of
those tails is greatest modulo bounded width.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set

/-- Each tail is already large for the dual filter itself. -/
theorem all_tails {U : SetIdeal ℕ} (le : PcfProject.Ideal.Le (blockWidth C) U)
    (n : ℕ) : A n ∈ dual U :=
  (mem_dual _ _).mpr (le _ (compl_small n))

theorem active : TraceActive (chainPIdeal A) (blockWidth C) univ := by
  apply (traceActive_chainPIdeal_iff antitone (blockWidth_admissible proper)
    (blockWidth_fsigma finite).positivePseudointersections).mpr
  intro n
  rw [univ_inter]
  intro small
  apply proper
  exact (blockWidth C).subset_small ((blockWidth C).union_small small (compl_small n))
    fun i _ => Classical.em (i ∈ A n)

theorem no_maximum : ¬ HasTraceMaximum (chainPIdeal A) (blockWidth C) univ :=
  fun h => not_widthLoss ((hasTraceMaximum_blockWidth_iff antitone finite locallyFinite).mp h)

end InfinitaryCombinatorics.SetIdeal.Triangular
