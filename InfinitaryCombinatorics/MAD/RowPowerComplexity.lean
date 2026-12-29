import InfinitaryCombinatorics.Filters.FiniteCodes
import InfinitaryCombinatorics.MAD.FiniteBlocksRB
import InfinitaryCombinatorics.MAD.RowPowerBorel

/-!
# Continuous reductions to Fσ ideals and their row powers

The finite-block map transfers the finite-set test to any admissible
Fσ ideal. Assigning one such test to each row realizes an arbitrary
countable intersection of Fσ sets.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem FSigma.continuous_reduction {J : SetIdeal ℕ} (h : FSigma J) (ha : Admissible J)
    (F : ℕ → Set (ℕ → Bool)) (hc : ∀ n, IsClosed (F n)) :
    ∃ g : (ℕ → Bool) → ℕ → Bool, Continuous g ∧ ∀ x, g x ∈ codes J ↔ x ∈ ⋃ n, F n := by
  obtain ⟨f,hf⟩ := (h.fin_rb ha).rk
  obtain ⟨g,hg,test⟩ := continuous_reduction_finiteSet F hc
  rw [← hf] at test
  refine ⟨fun x i => g x (f i),?_,test⟩
  exact continuous_pi fun i => (continuous_apply (f i)).comp hg

theorem rowPower_continuous_reduction (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ}
    (h : FSigma J) (ha : Admissible J)
    (F : ℕ → ℕ → Set (ℕ → Bool)) (hc : ∀ i n, IsClosed (F i n)) :
    ∃ g : (ℕ → Bool) → ℕ → Bool, Continuous g ∧
      ∀ x, g x ∈ codes (rowPower e J) ↔ x ∈ ⋂ i, ⋃ n, F i n := by
  choose g hg test using fun i => h.continuous_reduction ha (F i) (hc i)
  refine ⟨fun x k => g (e k).1 x (e k).2,?_,?_⟩
  · exact continuous_pi fun k => (continuous_apply (e k).2).comp (hg (e k).1)
  intro x
  simp only [codes_rowPower,mem_iInter,mem_preimage,Equiv.apply_symm_apply]
  exact forall_congr' fun i => test i x

end InfinitaryCombinatorics.SetIdeal
