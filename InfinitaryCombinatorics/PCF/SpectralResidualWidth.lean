import InfinitaryCombinatorics.PCF.SpectralPaidRows

/-!
# Local residual spectra away from the maximum

At the maximum no bound is needed at all. For a proper label only the
high labels occurring on one generator after removing the common list
are counted.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ν τ : Cardinal.{u}}

/-- No width test is needed at a maximum. -/
theorem AffordableTest.of_greatest (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (h : Possible a ν)
    (greatest : ∀ τ, Possible a τ → τ ≤ ν) (Λ : Set Cardinal.{u}) :
    AffordableTest a Λ ν := by
  obtain ⟨G,hg⟩ := progressive_generator hr hp h
  obtain ⟨i,_⟩ := h.lower hr
  letI : Nonempty I := ⟨i⟩
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  refine ⟨G,2 ^ #I,hg,?_,(below_iff_onSupport hr).mpr ?_⟩
  · have sub : freshSpectrum a Λ G ⊆ range k := by
      intro θ hθ
      obtain ⟨U,hu,_,ht⟩ := hθ.1
      exact (hk _).mp ⟨((possible_restrict_iff hr _).mpr hθ.1).1,U,hu,ht⟩
    have he := mk_range_le_lift (f := k)
    rw [lift_id'.{u,u+1},mk_set] at he
    exact (mk_le_mk_of_subset sub).trans he
  intro τ hτ
  have ht' := ((possible_restrict_iff hr _).mpr hτ).1
  obtain ⟨U,hu,_,ht⟩ := hτ
  exact Order.lt_succ_iff.mpr (greatest _ ⟨ht',U,hu,ht⟩)

/-- Upper labels on one support; the support need not contain every
coordinate of the product. -/
def upperTrace (a : I → Cardinal.{u}) (μ : Cardinal.{u}) (S : Set I) :
    Set Cardinal.{u} := {ρ | μ < ρ ∧ OnSupport a S ρ}

/-- Only labels strictly between μ and the maximum require a test.
The total spectrum need not itself be listed in μ positions. -/
theorem spectral_of_residual_tests
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (tests : ∀ ν, Possible a ν → μ < ν → (∃ τ, Possible a τ ∧ ν < τ) →
      ∃ S, Generates a ν S ∧ #↥(upperTrace a μ S \ P : Set _) < lift.{u+1} μ) :
    HasSpectralSystem a := by
  classical
  let Λ := {ν | Possible a ν ∧ (ν ≤ μ ∨ ν ∈ P)}
  apply (old.add_upper_rows hr hp hpre P pay).system_of_tests hr hp sep
  intro ν hn
  by_cases high : μ < ν
  · by_cases last : ∃ τ, Possible a τ ∧ ν < τ
    · obtain ⟨S,hS,bound⟩ := tests ν hn high last
      have sub : freshSpectrum a Λ S ⊆ upperTrace a μ S \ P := by
        intro θ h
        have poss : Possible a θ := by
          obtain ⟨U,hu,_,ht⟩ := h.1
          exact ⟨((possible_restrict_iff hr _).mpr h.1).1,U,hu,ht⟩
        exact ⟨⟨lt_of_not_ge fun h' => h.2 ⟨poss,Or.inl h'⟩,h.1⟩,fun h' =>
          h.2 ⟨poss,Or.inr h'⟩⟩
      obtain ⟨χ,hχ,le⟩ := lt_lift_iff.mp bound
      exact ⟨S,χ,hS,(mk_le_mk_of_subset sub).trans le.ge,
        below_mono a (high.trans (Order.lt_succ ν)).le _ (hpre _ hχ)⟩
    exact AffordableTest.of_greatest hr hp hn
      (fun τ hτ => le_of_not_gt fun h => last ⟨τ,hτ,h⟩) Λ
  obtain ⟨S,hS⟩ := progressive_generator hr hp hn
  refine ⟨S,0,hS,?_,(belowIdeal a _).subset_small (belowIdeal a _).empty_small ?_⟩
  · have he : freshSpectrum a Λ S = ∅ := by
      ext θ
      refine iff_of_false (fun h => h.2 ?_) (notMem_empty _)
      obtain ⟨U,hu,_,ht⟩ := h.1
      exact ⟨⟨((possible_restrict_iff hr _).mpr h.1).1,U,hu,ht⟩,
        Or.inl ((Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small _ h.1)).trans
          (le_of_not_gt high))⟩
    change #(freshSpectrum a Λ S) ≤ _
    simp [he]
  exact fun i h => ((hr i).pos.not_ge h).elim

end InfinitaryCombinatorics.PCF
