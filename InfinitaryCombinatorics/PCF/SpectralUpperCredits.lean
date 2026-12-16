import InfinitaryCombinatorics.PCF.SpectralFiniteCredits

/-!
# Local credits above a cut

A common exception list may still be used. Only the high labels left
after removing both the common list and the individual test's credits
are counted. Neither the maximum nor any low test needs a budget.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Strong nesting with a finite number of credits per label but no
uniform bound on how many labels a test may credit. -/
theorem spectral_of_upper_credits
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (D : Cardinal.{u} → Set Cardinal.{u}) (fin : FiniteCredits D)
    (tests : ∀ ν, Possible a ν → μ < ν → (∃ τ, Possible a τ ∧ ν < τ) →
      ∃ S, Generates a ν S ∧ #↥(upperTrace a μ S \ (P ∪ D ν) : Set _) < lift.{u+1} μ) :
    HasSpectralSystem a := by
  classical
  let Λ := {ν | Possible a ν ∧ (ν ≤ μ ∨ ν ∈ P)}
  apply (old.add_upper_rows hr hp hpre P pay).system_of_credits hr hp sep D fin
  intro ν hn
  by_cases high : μ < ν
  · by_cases last : ∃ τ, Possible a τ ∧ ν < τ
    · obtain ⟨S,hS,bound⟩ := tests ν hn high last
      have sub : freshSpectrum a (Λ ∪ D ν) S ⊆ upperTrace a μ S \ (P ∪ D ν) := by
        intro θ h
        have poss : Possible a θ := by
          obtain ⟨U,hu,_,ht⟩ := h.1
          exact ⟨((possible_restrict_iff hr _).mpr h.1).1,U,hu,ht⟩
        exact ⟨⟨lt_of_not_ge fun h' => h.2 (.inl ⟨poss,Or.inl h'⟩),h.1⟩,fun h' =>
          h.2 (h'.imp_left fun p => ⟨poss,Or.inr p⟩)⟩
      obtain ⟨χ,hχ,le⟩ := lt_lift_iff.mp bound
      exact ⟨S,χ,hS,(mk_le_mk_of_subset sub).trans le.ge,
        below_mono a (high.trans (Order.lt_succ ν)).le _ (hpre _ hχ)⟩
    exact AffordableTest.of_greatest hr hp hn
      (fun τ hτ => le_of_not_gt fun h => last ⟨τ,hτ,h⟩) (Λ ∪ D ν)
  obtain ⟨S,hS⟩ := progressive_generator hr hp hn
  refine ⟨S,0,hS,?_,(belowIdeal a _).subset_small (belowIdeal a _).empty_small ?_⟩
  · have he : freshSpectrum a (Λ ∪ D ν) S = ∅ := by
      ext θ
      refine iff_of_false (fun h => h.2 (.inl ?_)) (notMem_empty _)
      obtain ⟨U,hu,_,ht⟩ := h.1
      exact ⟨⟨((possible_restrict_iff hr _).mpr h.1).1,U,hu,ht⟩,
        Or.inl ((Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small _ h.1)).trans
          (le_of_not_gt high))⟩
    change #(freshSpectrum a (Λ ∪ D ν) S) ≤ _
    simp [he]
  exact fun i h => ((hr i).pos.not_ge h).elim

end InfinitaryCombinatorics.PCF
