import Formalizations.MeetingMADAdditive.Borel

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

noncomputable def sumWeights {d : ℕ} (w : Fin d → ℕ → ℝ≥0) (i : ℕ) : ℝ≥0 :=
  ∑ j, w j i

/-- A fixed finite maximum of additive row masses is equivalent to
their sum, with the genuine physical row partition unchanged. -/
theorem rawRowMass_sumWeights {d : ℕ} (C : RowSystem) (w : Fin d → ℕ → ℝ≥0)
    (X : Set ℕ) (n : ℕ) :
    rawRowMass C (sumWeights w) X n = ∑ j, rawRowMass C (w j) X n := by
  classical
  unfold rawRowMass sumWeights
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i ∈ X <;> simp [h]

/-- The finite-maximum condition, literally uniform boundedness of
all component masses (one bound for the finite whole vector). -/
def jointAdditiveIdeal {d : ℕ} (C : RowSystem) (w : Fin d → ℕ → ℝ≥0) : SetIdeal ℕ where
  Small S := ∀ j, (naturalAdditiveIdeal C (w j)).Small S
  empty_small j := (naturalAdditiveIdeal C (w j)).empty_small
  subset_small h hsub j := (naturalAdditiveIdeal C (w j)).subset_small (h j) hsub
  union_small h h' j := (naturalAdditiveIdeal C (w j)).union_small (h j) (h' j)

theorem jointAdditive_small_iff_common_bound {d : ℕ} (C : RowSystem)
    (w : Fin d → ℕ → ℝ≥0) (X : Set ℕ) :
    (jointAdditiveIdeal C w).Small (· ∈ X) ↔
      ∃ K : ℝ≥0, ∀ n j, rawRowMass C (w j) X n ≤ K := by
  constructor
  · intro h
    choose M hM using fun j => (naturalAdditive_small_iff C (w j) X).mp (h j)
    refine ⟨∑ j, M j,fun n j => (hM j n).trans ?_⟩
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)
  · rintro ⟨K,hK⟩ j
    exact (naturalAdditive_small_iff C (w j) X).mpr ⟨K,fun n => hK n j⟩

theorem jointAdditive_small_iff_sum {d : ℕ} (C : RowSystem)
    (w : Fin d → ℕ → ℝ≥0) (X : Set ℕ) :
    (jointAdditiveIdeal C w).Small (· ∈ X) ↔
      (naturalAdditiveIdeal C (sumWeights w)).Small (· ∈ X) := by
  rw [jointAdditive_small_iff_common_bound,naturalAdditive_small_iff]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨(d : ℝ≥0)*K,fun n => ?_⟩
    rw [rawRowMass_sumWeights]
    calc
      _ ≤ ∑ _ : Fin d, K := Finset.sum_le_sum (fun j _ => hK n j)
      _ = _ := by simp [nsmul_eq_mul]
  · rintro ⟨M,hM⟩
    refine ⟨M,fun n j => ?_⟩
    apply (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    rw [← rawRowMass_sumWeights]
    exact hM n

theorem jointAdditive_katetov_sum {d : ℕ} (C : RowSystem)
    (w : Fin d → ℕ → ℝ≥0) :
    Katetov (jointAdditiveIdeal C w) (naturalAdditiveIdeal C (sumWeights w)) :=
  ⟨id,fun X h => (jointAdditive_small_iff_sum C w X).mp h⟩

theorem sum_katetov_jointAdditive {d : ℕ} (C : RowSystem)
    (w : Fin d → ℕ → ℝ≥0) :
    Katetov (naturalAdditiveIdeal C (sumWeights w)) (jointAdditiveIdeal C w) :=
  ⟨id,fun X h => (jointAdditive_small_iff_sum C w X).mpr h⟩

theorem jointAdditive_Fsigma {d : ℕ} (C : RowSystem)
    (w : Fin d → ℕ → ℝ≥0) :
    ∃ F : ℕ → Set (ℕ → Bool), (∀ K, IsClosed (F K)) ∧
      {χ | (jointAdditiveIdeal C w).Small (fun p => χ p = true)} = ⋃ K, F K := by
  obtain ⟨F,hF,he⟩ := naturalAdditiveIdeal_Fsigma C (sumWeights w)
  refine ⟨F,hF,?_⟩
  rw [← he]
  ext χ
  exact jointAdditive_small_iff_sum C w {i | χ i = true}

/-- Exact same classification for finite maxima of rowwise additive
weights. There is no claim for the maximum of an unbounded family. -/
theorem joint_additive_dichotomy {d : ℕ} {C : RowSystem} (P : NaturalPartition C)
    (w : Fin d → ℕ → ℝ≥0) (hp : (jointAdditiveIdeal C w).IsProper) :
    (Katetov (jointAdditiveIdeal C w) edFinIdeal ∨ SummableBelow (jointAdditiveIdeal C w)) ∧
    ¬ (Katetov (jointAdditiveIdeal C w) edFinIdeal ∧ SummableBelow (jointAdditiveIdeal C w)) := by
  have hproper : (naturalAdditiveIdeal C (sumWeights w)).IsProper := by
    intro h
    apply hp
    exact (jointAdditive_small_iff_sum C w univ).mpr h
  refine ⟨?_,fun h => summableBelow_incompatible_edFin h.2 h.1⟩
  rcases (natural_additive_dichotomy P (sumWeights w) hproper).1 with h|h
  · exact Or.inl ((jointAdditive_katetov_sum C w).trans h)
  · obtain ⟨v,hv,hp,ht,hK⟩ := h
    exact Or.inr ⟨v,hv,hp,ht,hK.trans (sum_katetov_jointAdditive C w)⟩

end Formalizations.MeetingMADAdditive