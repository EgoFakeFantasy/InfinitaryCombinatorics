import InfinitaryCombinatorics.Forcing.MadExhaustion

/-!
# Destruction by random forcing supplies an analytic P-ideal extension

Brendle–Guzmán–Hrušák–Raghavan, Proposition 30(3–4), random part.
This uses the whole given finite measure algebra, not just a probability
space with a specified generating family. No large cardinal or definability
assumption on the ground ideal is needed.
-/

namespace InfinitaryCombinatorics.Forcing.Random
open Set SetIdeal MeasureTheory MADTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {p : Completion (Poset μ)} {v : ℕ → Completion (Poset μ)} {J : SetIdeal ℕ}

theorem hits_events (nonzero : p ≠ ⊥) (inf : p ≤ infiniteValue v)
    (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) :
    ∃ E : ℕ → Set X, (∀ i, MeasurableSet (E i)) ∧ Admissible (Hits.is_submeasure μ E).exh ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → (Hits.is_submeasure μ E).exh.Small (· ∈ a) := by
  choose E m ve using fun i => representative (p ⊓ v i)
  have eq (s : Set ℕ) : (Hits.is_submeasure μ E).exh.Small (· ∈ s) ↔ p ⊓ meetValue v s = ⊥ := by
    rw [Hits.exh_iff μ m,← value_bot (Hits.measurable_recur m _),Hits.value_recur μ m ve]
  refine ⟨E,m,⟨?_,fun i =>
    (Hits.is_submeasure μ E).finite_exh (finite_singleton i)⟩,?_⟩
  · intro h
    have u : meetValue v univ = infiniteValue v := by
      unfold meetValue
      refine congrArg infiniteValue ?_
      funext i
      simp only [Pi.inf_apply,checkSubset,Set.mem_univ,if_true]
      exact inf_top_eq _
    apply nonzero
    exact (inf_of_le_left inf).symm.trans ((congrArg (fun b : Completion (Poset μ) => p ⊓ b)
      u.symm).trans ((eq univ).mp h))
  intro a ha
  have l := (miss a ha).trans_eq (finiteOn_eq v a)
  exact (eq a).mpr (bot_unique ((inf_le_inf_right _ l).trans compl_inf_eq_bot.le))

theorem hits_extension (nonzero : p ≠ ⊥) (inf : p ≤ infiniteValue v)
    (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) :
    ∃ φ : Set ℕ → ℝ≥0∞, ∃ h : IsSubmeasure φ, LowerSC φ ∧ Admissible h.exh ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → h.exh.Small (· ∈ a) := by
  obtain ⟨E,_,a,h⟩ := hits_events nonzero inf miss
  exact ⟨_,Hits.is_submeasure μ E,Hits.lower_sc μ E,a,h⟩

theorem noP_orthogonal_bot (n : NoPEnvelope J) (inf : p ≤ infiniteValue v)
    (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) : p = ⊥ := by
  by_contra nz
  obtain ⟨_,h,l,a,e⟩ := hits_extension nz inf miss
  exact n _ a (h.exh_analytic_pIdeal l).1 (h.pIdeal_exh l) e

/-- Even the Borel-only variant of the finite-square test suffices. -/
theorem square_no_orthogonal (n : BorelSquareLike J) (inf : p ≤ infiniteValue v)
    (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) : p = ⊥ := by
  by_contra nz
  obtain ⟨_,h,l,a,e⟩ := hits_extension nz inf miss
  exact n _ a (h.exh_borel l) ((h.pIdeal_exh l).weakP a.1).not_finiteSquare ⟨id,e⟩

theorem preserves_noP_mad {A : Set (Set ℕ)} (h : NoPEnvelope (generatedIdeal A))
    (inf : p ≤ infiniteValue v) (miss : ∀ a ∈ A, p ≤ finiteOn v a) :
    p = ⊥ := noP_orthogonal_bot h inf (fun _ e => finiteOn_ideal e miss)

theorem square_preserves_mad {A : Set (Set ℕ)} (h : FiniteSquareLike (generatedIdeal A))
    (inf : p ≤ infiniteValue v) (miss : ∀ a ∈ A, p ≤ finiteOn v a) :
    p = ⊥ := preserves_noP_mad h.noPEnvelope inf miss

end InfinitaryCombinatorics.Forcing.Random
