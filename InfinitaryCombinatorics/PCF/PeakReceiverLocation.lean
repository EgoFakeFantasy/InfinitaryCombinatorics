import InfinitaryCombinatorics.PCF.PeakFrechetRectangle

/-!
# Peak receivers stay within a single gap and escape each fixed block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem PeakReadings.address_window (h : PeakReadings k μ G H p i τ x)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (n : ℕ) : i ≤ x n ∧ ∀ j, τ < k j → x n < j := by
  have h0 (j) := (hu.trans (hk j)).le
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.limit)
  have hs := hc.singular hg hi hu (hk i)
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have hl := hU.lower hc hg hi hs (fun t => finStep_regular (h0 t) (p n))
    (fun _ => lt_finStep_succ _ _) (h.row n U hU)
  refine ⟨le_of_not_gt fun hn => hl.not_ge (finStep_lt (hg hn) hs _).le,?_⟩
  intro j hj
  exact hg.lt_iff_lt.mp (((lt_finStep_succ _ _).trans_le
    (h.le h0 (fun t => (mk_ord_toType δ).trans_lt (hk t)) n)).trans hj)

theorem PeakReadings.eventually_beyond (h : PeakReadings k μ G H p i τ x)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hn : τ ∉ range (horizontalRow k 0)) :
    ∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n) := by
  obtain ⟨a,ha⟩ := h.escape (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hw hn i
  refine ⟨a,fun n hna => le_of_not_gt fun hlt => ?_⟩
  exact ha n hna (le_antisymm (omegaStep_le hlt (omegaStep_singular (hu.trans (hk i)).le))
    (omegaStep_monotone (hg.monotone (h.address_window hu hk hg hc n).1)))

end InfinitaryCombinatorics.PCF
