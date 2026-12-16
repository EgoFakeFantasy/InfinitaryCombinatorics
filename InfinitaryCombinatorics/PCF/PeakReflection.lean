import InfinitaryCombinatorics.PCF.PeakSpectrumColours

/-!
# The first omitted terminal station controls a whole tail of heights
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
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- Once the original terminal position has entered a generator, so
has every corresponding peak. -/
theorem PeakGeneratorGrid.down (h : PeakGeneratorGrid k μ G H p)
    (hj : j ∈ H) (hi : (j,0) ∈ G ν) (n : ℕ) :
    (j,p n+1) ∈ G ν :=
  h.system.transitive _ (j,0) hi (h.tail j hj n)

/-- One omission forces simultaneous avoidance at all later stations.
This argument needs no countable-completeness assumption on a law. -/
theorem PeakGeneratorGrid.first_omission (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hj : j ∈ H) (hn : (j,0) ∉ G ν) :
    ∃ d, ∀ n ≥ d, ∀ l ∈ H, j ≤ l → (l,p n+1) ∉ G ν := by
  obtain ⟨d,hd⟩ := missing_pure_tail hk hw h.system hn
  refine ⟨d,fun n hn' l hl hjl he => ?_⟩
  apply hd _ (hn'.trans (h.grows n).le)
  rcases hjl.eq_or_lt with rfl|hlt
  · exact he
  exact h.system.transitive _ (l,p n+1) he (h.nested l hl j hj hlt n)

/-- Every terminal trace on the retained grid is an initial segment. -/
theorem PeakGeneratorGrid.terminal_initial (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hj : j ∈ H) (hl : l ∈ H) (hjl : j ≤ l) (he : (l,0) ∈ G ν) :
    (j,0) ∈ G ν := by
  by_contra hn
  obtain ⟨d,hd⟩ := h.first_omission hk hw hj hn
  exact hd d le_rfl l hl hjl (h.down hl he d)

end InfinitaryCombinatorics.PCF
