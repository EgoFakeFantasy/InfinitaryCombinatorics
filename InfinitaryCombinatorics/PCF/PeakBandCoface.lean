import InfinitaryCombinatorics.PCF.PeakCutInterpolation

/-!
# One actual upper coordinate and one original lower station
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
theorem PeakReadings.cap (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hy : PeakBetween k G H p j n y) (hj : j < i) :
    y ∈ G (finStep (k (x n)) (p n+1)) := by
  obtain ⟨t,ht,hjt,hti⟩ := h.limit.2 j hj
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  exact h.grid.system.transitive _ (t,p n+1)
    (h.grid.cover hk hp hU n (h.row n U hU) ht hti) (hy.upper t ht hjt)

theorem PeakReadings.terminal_cap (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hy : PeakBetween k G H p j n y) (hj : j < i) :
    y ∈ G τ :=
  h.grid.system.transitive _ (x n,p n+1) (h.upper hk hp ⟨n⟩) (h.cap hk hp hy hj)

/-- The left station depends only on the tested low generator
and the fixed horizontal row, not on any interpolation. -/
theorem PeakReadings.exclude_fixed (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hv : ν < finStep (k (x n)) (p n+1)) :
    ∃ t ∈ H, t < i ∧ ∀ j, t < j → ∀ y, PeakBetween k G H p j n y → y ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ t ∈ H, t < i ∧ (t,p n+1) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact pairedRow_le_of_generator hk hp h.grid.system hU.ultra (h.row n U hU)
      (U.eventually_mono hU.sites fun t ht => Classical.byContradiction
        (fun hm => hn ⟨t,ht.1,ht.2,hm⟩))
  obtain ⟨t,ht,hti,ho⟩ := he
  exact ⟨t,ht,hti,fun _ htj y hy hm =>
    ho (h.grid.system.transitive _ y hm (hy.lower t ht htj))⟩

end InfinitaryCombinatorics.PCF
