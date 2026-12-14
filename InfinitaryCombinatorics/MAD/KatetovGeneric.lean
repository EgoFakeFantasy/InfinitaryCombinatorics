import InfinitaryCombinatorics.MAD.KatetovMaximal
import InfinitaryCombinatorics.MAD.OrbitConstruction

/-!
# Generic existence of tight Katětov-maximal MAD families

O. Guzmán, *Katětov order on MAD families*, §5, Lemma 54 and Theorem 55,
DOI 10.1017/jsl.2023.25. Generic existence means extension of each
infinite AD family of size below the continuum. It is not genericity
for a forcing notion, and maximality in the Katětov preorder is not a
claim of a greatest element.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

/-- The orbit criterion on the true positive restrictions. Only the AD
property of the orbit family is required, not our stronger construction
invariant. Identity is the empty word. -/
theorem Orbit.Covers.uniform {S : Set Orbit.Shift} {A : Set (Set ℕ)}
    (h : Orbit.Covers S A) (ha : R0.AlmostDisjoint A) (hf : ADFamily (Orbit.family S A)) :
    KatetovUniform (Orbit.family S A) :=
  uniform_of_generator_maps (h.separable ha hf).mad (fun _ => h.maps)

/-- The full witness also has size continuum, complete separability and
one member hitting every row of a prescribed countable positive list. -/
theorem tight_katetov_extension {A : Set (Set ℕ)} (h : boundingNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ Tight D ∧
      KatetovUniform D ∧ KatetovMaximal D ∧
      ∀ X : ℕ → Set ℕ, (∀ n, ¬ InIdeal D (X n)) →
        ∃ b ∈ D, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite := by
  obtain ⟨D,had,hm,hd,hcs,ht,hf,hr⟩ := Orbit.tight_orbit_extension h ha hc
  have hu := uniform_of_generator_maps hm hf
  exact ⟨D,had,hm,hd,hcs,ht,hu,ht.maximal_iff_uniform.mpr hu,hr⟩

/-- Guzmán, Theorem 55. -/
theorem tight_katetov_generic (h : boundingNumber = 𝔠) :
    ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ Tight D ∧ KatetovMaximal D := by
  intro A ha hc
  obtain ⟨D,had,_,_,_,ht,_,hk,_⟩ := tight_katetov_extension h ha hc
  exact ⟨D,had,ht,hk⟩

theorem tight_katetov_of_b_eq_c (h : boundingNumber = 𝔠) :
    ∃ D, MAD D ∧ #D = 𝔠 ∧ Tight D ∧ KatetovMaximal D := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hm,hd,_,ht,_,hk,_⟩ := tight_katetov_extension h ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,hm,hd,ht,hk⟩

end InfinitaryCombinatorics.MADTheory
