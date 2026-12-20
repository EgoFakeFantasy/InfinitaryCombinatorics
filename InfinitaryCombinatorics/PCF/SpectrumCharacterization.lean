import InfinitaryCombinatorics.PCF.StrongGenerators

/-! # Spectral tests for the Strong Hypothesis

For the converse only the upper bound on non-coordinate values is
needed. The given ideal in an ordinary representation extends to an
ultrafilter dual without changing its true cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v

theorem shelahStrong_iff_progressive_spectrum :
    ShelahStrong.{u} ↔ ∀ (I : Type u) (a : I → Cardinal.{u}),
      (∀ i, (a i).IsRegular) → (∀ i, #I < a i) → ∀ τ,
        (Possible a τ ↔ τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ τ = Order.succ μ) := by
  refine ⟨fun h _ _ hr hp _ => h.possible_iff hr hp, fun all μ hm => ?_⟩
  refine le_antisymm (csSup_le' (s := {τ | Represented μ μ.ord.cof τ}) ?_)
    (ppAt_bounds hm le_rfl).1
  rintro τ ⟨ht, S, a, J, _, _, ha, hp, hj, _, hc⟩
  have poss := possible_of_tcf ha.regular hj ht hc
  rcases (all S a ha.regular hp τ).mp poss with ⟨i, rfl⟩ | ⟨ν, lim, rfl⟩
  · exact (ha.below i).le.trans (Order.le_succ _)
  apply Order.succ_le_succ
  by_contra! lt
  obtain ⟨i, hi, _⟩ := lim.2 _ lt
  exact hi.not_ge (ha.below i).le

/-- All regular labels can be chosen at once. Requiring the whole
closed nested system is equivalent to requiring the individual generators. -/
theorem shelahStrong_iff_initial_systems :
    ShelahStrong.{u} ↔ ∀ (I : Type u) (a : I → Cardinal.{u}),
      (∀ i, (a i).IsRegular) → (∀ i, #I < a i) →
        ∀ (X : Type v) (b : X → Cardinal.{u}), (∀ x, (b x).IsRegular) →
          SpectralSystem a b (fun x => {i | a i ≤ b x}) := by
  constructor
  · exact fun h _ _ hr hp _ _ hb => h.initial_system hr hp hb
  intro all
  exact shelahStrong_iff_initial_generators.mpr (fun I a τ hr hp ht =>
    (all I a hr hp (ULift.{v} Unit) (fun _ => τ) (fun _ => ht)).generates ⟨()⟩)

end InfinitaryCombinatorics.PCF
