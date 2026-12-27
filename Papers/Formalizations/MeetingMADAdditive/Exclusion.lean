import Formalizations.MeetingMADAdditive.High
import Mathlib.Analysis.SpecificLimits.Basic

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

theorem finite_weight_eq (v : ℕ → ℝ≥0) (S : Finset ℕ) :
    weight v (↑S : Set ℕ) = ∑ i ∈ S, (v i : ℝ≥0∞) := by
  classical
  unfold weight
  rw [tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem hi _)
  · intro i hi
    exact Set.indicator_of_notMem hi _

theorem summable_finite_small (v : ℕ → ℝ≥0) {X : Set ℕ} (hX : X.Finite) :
    (summableIdeal v).Small (· ∈ X) := by
  rw [summable_eq_exh]
  exact (weight_submeasure v).finite_exh hX

/-- A hypothetical reduction gives in every requested width an actual
finite target set of uniformly tiny weight. No source injectivity is
assumed; repeated target values can only reduce its total weight. -/
theorem edFin_small_weight_packet (v : ℕ → ℝ≥0)
    (ht : Tall (summableIdeal v)) (f : EDFinPoint → ℕ)
    (red : KatetovMap (summableIdeal v) edFinIdeal f) (k : ℕ) :
    ∃ S : Finset ℕ, weight v (↑S : Set ℕ) ≤ (2⁻¹ : ℝ≥0∞)^k ∧
      ∃ n, k+1 ≤ (trace edFinDomain (f ⁻¹' (↑S : Set ℕ)) n).ncard := by
  classical
  let ε : ℝ≥0 := (2⁻¹ : ℝ≥0)^k / ((k : ℝ≥0)+1)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N,hN⟩ := (summable_tall_iff v).mp ht (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr he)
  have hs : (summableIdeal v).Small (· ∈ Set.Iio N) :=
    summable_finite_small v (finite_lt_nat N)
  obtain ⟨K,hK⟩ := red (Set.Iio N) hs
  let n := K+k
  let T := trace edFinDomain (f ⁻¹' Set.Iio N) n
  have hT : T.Finite := (Finset.range (n+1)).finite_toSet.subset (trace_admissible _ _ _)
  have htcard : hT.toFinset.card ≤ K := by
    rw [← Set.ncard_eq_toFinset_card _ hT]
    exact hK n
  have hTsub : hT.toFinset ⊆ Finset.range (n+1) := by
    intro i hi
    exact (hT.mem_toFinset.mp hi).1
  let V := Finset.range (n+1) \ hT.toFinset
  have hV : k+1 ≤ V.card := by
    change k+1 ≤ (Finset.range (n+1) \ hT.toFinset).card
    rw [Finset.card_sdiff_of_subset hTsub,Finset.card_range]
    dsimp [n]
    omega
  obtain ⟨P,hP,hpc⟩ := Finset.exists_subset_card_eq hV
  let g (j : ℕ) : EDFinPoint :=
    ⟨(n,j % (n+1)),Finset.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_succ _))⟩
  have gm (j : ℕ) (hj : j ∈ P) : j ∈ Finset.range (n+1) :=
    (Finset.mem_sdiff.mp (hP hj)).1
  have gc (j : ℕ) (hj : j ∈ P) : g j = ⟨(n,j),gm j hj⟩ := by
    apply Subtype.ext
    exact Prod.ext rfl (Nat.mod_eq_of_lt (Finset.mem_range.mp (gm j hj)))
  let S := P.image (f ∘ g)
  have hlarge (i : ℕ) (hi : i ∈ S) : N ≤ i := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    by_contra! h
    have hlt : f ⟨(n,j),gm j hj⟩ < N := by
      simpa only [Function.comp_apply,gc j hj] using h
    have htrace : j ∈ T := ⟨gm j hj,hlt⟩
    exact (Finset.mem_sdiff.mp (hP hj)).2 (hT.mem_toFinset.mpr htrace)
  have hw (i : ℕ) (hi : i ∈ S) : v i ≤ ε := ENNReal.coe_le_coe.mp (hN i (hlarge i hi))
  have hsc : S.card ≤ k+1 := (Finset.card_image_le).trans_eq hpc
  have hsum : ∑ i ∈ S, v i ≤ (2⁻¹ : ℝ≥0)^k := by
    calc
      _ ≤ ∑ i ∈ S, ε := Finset.sum_le_sum hw
      _ = (S.card : ℝ≥0)*ε := by simp [nsmul_eq_mul]
      _ ≤ ((k : ℝ≥0)+1)*ε := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hsc) (by positivity)
      _ = _ := by
        dsimp [ε]
        field_simp
  have hweight : weight v (↑S : Set ℕ) ≤ (2⁻¹ : ℝ≥0∞)^k := by
    rw [finite_weight_eq]
    have ec : ((∑ i ∈ S, v i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ S, (v i : ℝ≥0∞) := by norm_cast
    rw [← ec]
    simpa only [ENNReal.coe_pow,ENNReal.coe_inv_two] using ENNReal.coe_le_coe.mpr hsum
  have shr : (↑P : Set ℕ) ⊆ trace edFinDomain (f ⁻¹' (↑S : Set ℕ)) n := by
    intro j hj
    refine ⟨gm j hj,?_⟩
    change f ⟨(n,j),gm j hj⟩ ∈ S
    rw [← gc j hj]
    exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
  refine ⟨S,hweight,n,?_⟩
  have hcard := Set.ncard_le_ncard shr
    ((Finset.range (n+1)).finite_toSet.subset (trace_admissible _ _ _))
  rw [Set.ncard_coe_finset,hpc] at hcard
  exact hcard

/-- The disjointness of selected source rows is not needed: arbitrarily
large row widths already contradict ED_fin, even if a row is reused.
The actual resulting union of image packets has finite summable weight. -/
theorem tall_summable_not_katetov_edFin (v : ℕ → ℝ≥0)
    (ht : Tall (summableIdeal v)) :
    ¬ Katetov (summableIdeal v) edFinIdeal := by
  classical
  rintro ⟨f,red⟩
  choose P hp hwidth using fun k => edFin_small_weight_packet v ht f red k
  let p (k : ℕ) : Set ℕ := ↑(P k)
  have hsum : (∑' k, weight v (p k)) ≠ ∞ := by
    have hle : (∑' k, weight v (p k)) ≤ (∑' k : ℕ, (2⁻¹ : ℝ≥0∞)^k) :=
      tsum_le_tsum hp
    rw [ENNReal.tsum_geometric_two] at hle
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hsmall : (summableIdeal v).Small (· ∈ ⋃ k, p k) := by
    rw [summable_eq_exh]
    exact (weight_submeasure v).sum_exh (weight_lsc v) p
      (fun k => (weight_submeasure v).finite_exh (P k).finite_toSet) hsum
  obtain ⟨K,hK⟩ := red (⋃ k,p k) hsmall
  obtain ⟨n,hn⟩ := hwidth K
  have hsub : trace edFinDomain (f ⁻¹' p K) n ⊆ trace edFinDomain (f ⁻¹' ⋃ k,p k) n :=
    trace_mono (preimage_mono (subset_iUnion p K)) n
  have hc := Set.ncard_le_ncard hsub
    ((Finset.range (n+1)).finite_toSet.subset (trace_admissible _ _ _))
  exact (Nat.not_succ_le_self K) (hn.trans (hc.trans (hK n)))

end Formalizations.MeetingMADAdditive