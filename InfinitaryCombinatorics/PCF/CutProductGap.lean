import InfinitaryCombinatorics.PCF.TerminalSquareSurvival

/-!
# Where all actual row factors lie below the same singular cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem CutLaw.gap_of_above (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hg : Order.succ (k i) < τ) : ∀ j < i, omegaStep (k j) < k i := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  intro j hj
  refine lt_of_le_of_ne (omegaStep_le (h.strict hj) hs) fun he => ?_
  let a := horizontalRow k 0
  have hr (x) : (a x).IsRegular := rowArray_regular h.aleph (x,0)
  have hconst : HasTrueCofinality (frame (fun _ => a j) U) (length (a j)) :=
    constant_tcf (hr j) ((h.size j).trans (base_lt_horizontalRow k 0 j)) hU.ultra.1
  have heq : U.Eventually fun t => a j = a t := by
    apply U.eventually_mono (U.eventually_and (hU.finalSeg _ hj) hU.sites)
    rintro t ⟨hjt,_,hti⟩
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (h.strict hjt).le)
      ((omegaStep_le (h.strict hti) hs).trans_eq he.symm))
  have hv := unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr hU.ultra.1 (hr j) heq hconst) ht
  exact hg.ne ((congrArg Order.succ he.symm).trans hv)

/-- Terminal and variable positive heights are treated together. -/
theorem CutRowData.below_at_gap (h : CutRowData k μ G C) (hs : (k i).IsSingular)
    (hgap : ∀ j < i, omegaStep (k j) < k i) (hj : j < i) (n : ℕ) :
    horizontalRow k n j < k i := by
  cases n with
  | zero => exact hs.isSuccLimit.succ_lt (hgap _ hj)
  | succ n => exact finStep_lt (h.strict hj) hs _

end InfinitaryCombinatorics.PCF
