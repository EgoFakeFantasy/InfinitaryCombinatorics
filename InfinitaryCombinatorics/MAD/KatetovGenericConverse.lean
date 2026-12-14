import InfinitaryCombinatorics.MAD.KatetovGeneric
import InfinitaryCombinatorics.MAD.TightObstruction

/-! O. Guzmán, *Katětov order on MAD families*, Corollary 58,
DOI 10.1017/jsl.2023.25. The obstruction applies already to tightness;
the forward construction needs both tightness and maximality. -/

namespace InfinitaryCombinatorics.MADTheory
open Cardinal Invariants

/-- The sharp threshold concerns extension of *every* small seed, not
existence of a single example. -/
theorem tight_katetov_generic_iff :
    (∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ Tight D ∧ KatetovMaximal D) ↔ boundingNumber = 𝔠 := by
  refine ⟨?_,tight_katetov_generic⟩
  intro h
  apply tight_generic_iff.mp
  intro A ha hc
  obtain ⟨D,he,ht,_⟩ := h A ha hc
  exact ⟨D,he,ht⟩

end InfinitaryCombinatorics.MADTheory
