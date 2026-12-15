import InfinitaryCombinatorics.PCF.SquareBlocks

/-!
# A genuine fixed-row transpose skips the whole ω² interval

The escape condition for a fixed site excludes every site in its
ω-block. We need only finitely many such exclusions at a time.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem FiniteRowTranspose.past (h : FiniteRowTranspose k U τ)
    (hχ : ℵ₀ ≤ χ)
    (hlo : ∀ n : ℕ, ∀ ρ, HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) U) (length ρ) → χ < ρ)
    (hs : χ.IsSingular) (m : ℕ) :
    omegaStep^[m] χ < τ := by
  obtain ⟨b,ht,⟨d,hd⟩,_,he⟩ := h
  have hstep (l : ℕ) : ∃ r : ℕ, ∀ n ≥ r, ∀ j,
      finStep (k j) (n+1) = b n → omegaStep^[l] χ ≤ k j := by
    induction l with
    | zero =>
      refine ⟨0,fun n _ j hj => le_of_not_gt fun hlt => ?_⟩
      exact (finStep_lt hlt hs (n+1)).not_ge ((hlo n _ (ht n)).le.trans_eq hj.symm)
    | succ l ih =>
      obtain ⟨r,hr⟩ := ih
      rw [Function.iterate_succ_apply']
      let α := omegaStep^[l] χ
      have hex : ∃ t : ℕ, ∀ n ≥ t, ∀ j, finStep (k j) (n+1) = b n →
          omegaStep (k j) ≠ omegaStep α := by
        by_cases h' : ∃ x, omegaStep (k x) = omegaStep α
        · obtain ⟨x,hx⟩ := h'
          rw [← hx]
          exact he x
        exact ⟨0,fun _ _ j _ h => h' ⟨j,h⟩⟩
      obtain ⟨t,ht'⟩ := hex
      refine ⟨max r t,fun n hn j hj => le_of_not_gt fun hlt => ?_⟩
      have hα := hχ.trans (le_iterate_omegaStep χ l)
      exact ht' n ((le_max_right _ _).trans hn) j hj
        (le_antisymm (omegaStep_le hlt (omegaStep_singular hα))
          (omegaStep_monotone (hr n ((le_max_left _ _).trans hn) j hj)))
  obtain ⟨r,hr⟩ := hstep m
  obtain ⟨hlt,j,hj⟩ := hd (max d r) (le_max_left _ _)
  exact (hr _ (le_max_right _ _) j hj).trans_lt
    (((lt_finStep_succ _ _).trans_eq hj).trans hlt)

end InfinitaryCombinatorics.PCF
