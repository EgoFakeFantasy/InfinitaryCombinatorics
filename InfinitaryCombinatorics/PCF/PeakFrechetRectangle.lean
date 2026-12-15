import InfinitaryCombinatorics.PCF.PeakHeightLimit

/-!
# Actual receiver heights avoid every smaller generator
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
theorem PeakReadings.le (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ℕ) : finStep (k (x n)) (p n+1) ≤ τ := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he := terminal_generator_large hk hp h.grid.system hU.ultra (h.terminal _ hU)
  exact pairedRow_le_of_generator hk hp h.grid.system hU.ultra (h.row n U hU)
    (U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      h.grid.system.transitive _ (j,0) hj.2 (h.grid.tail _ hj.1.1 n))

theorem PeakReadings.avoid (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hv : ν < τ) : ∃ a, ∀ n ≥ a, (x n,p n+1) ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ j ∈ H, j < i ∧ (j,0) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal _ hU)
      (U.eventually_mono hU.sites fun l hl => Classical.byContradiction
        (fun hm => hn ⟨l,hl.1,hl.2,hm⟩))
  obtain ⟨j,hj,hji,ho⟩ := he
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system ho
  refine ⟨a,fun n hn hm => ?_⟩
  exact ha _ (hn.trans (h.grid.grows n).le) (h.grid.system.transitive _ (x n,p n+1)
    hm (h.grid.cover hk hp hU n (h.row n _ hU) hj hji))

/-- No fixed minimal-pp block can recur cofinally in the sequence
of actual peak addresses of a missing terminal value. -/
theorem PeakReadings.escape (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hn : τ ∉ range (horizontalRow k 0)) (j : Point δ) :
    ∃ a, ∀ n ≥ a, omegaStep (k (x n)) ≠ omegaStep (k j) := by
  have hs := omegaStep_singular (hk j)
  have he : Order.succ (omegaStep (k j)) ≠ τ := fun he => hn ⟨j,he⟩
  rcases lt_or_gt_of_ne he with hlo|hhi
  · obtain ⟨ξ,hξ,ht⟩ := (h.grid.system.generates _).tail_of_minimal_pp
      hs (rowArray_regular hk) (rowArray_progressive hk hp) (hw j)
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    obtain ⟨d,hd⟩ := h.avoid hk hp hw hlo
    refine ⟨max m d,fun n hnm heq => ?_⟩
    exact hd n (le_of_max_le_right hnm) (ht (x n,p n+1)
      (hm _ ((le_of_max_le_left hnm).trans (h.grid.grows n).le) _
        (hξ.trans_eq heq.symm)) ((finStep_lt_omegaStep _ _).trans_eq heq))
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hU.ultra
  have hr : τ.IsRegular := unique_tcf _ ht (h.terminal _ hU) ▸ hν
  have hlt : τ < omegaStep (k j) := lt_of_le_of_ne (Order.lt_succ_iff.mp hhi)
    (fun h' => hs.not_isRegular (h' ▸ hr))
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact ⟨m,fun n hnm heq => (h.le hk hp n).not_gt
    (hm _ (hnm.trans (h.grid.grows n).le) _ (hlt.trans_eq heq.symm))⟩

end InfinitaryCombinatorics.PCF
