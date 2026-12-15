import InfinitaryCombinatorics.PCF.PeakBandSandwich

/-!
# Uniformly avoid one lower generator throughout a whole moving rectangle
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
/-- One left bound and one natural height work for every later
position, every later height and every admissible value simultaneously.
Neither bound depends on a graph, a mesh or an ultrafilter. -/
theorem PeakReadings.exclude_rectangle (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hv : ν < τ) :
    ∃ t ∈ H, t < i ∧ ∃ a : ℕ, ∀ j, t < j → ∀ n ≥ a, ∀ y,
      PeakBetween k G H p j n y → y ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ t ∈ H, t < i ∧ (t,0) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal _ hU)
      (U.eventually_mono hU.sites fun t ht => Classical.byContradiction
        (fun hm => hn ⟨t,ht.1,ht.2,hm⟩))
  obtain ⟨t,ht,hti,ho⟩ := he
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system ho
  refine ⟨t,ht,hti,a,fun _ htj n hn y hy hm => ?_⟩
  exact ha _ (hn.trans (h.grid.grows n).le)
    (h.grid.system.transitive _ y hm (hy.lower t ht htj))

end InfinitaryCombinatorics.PCF
