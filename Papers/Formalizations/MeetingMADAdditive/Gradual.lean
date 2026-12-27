import Formalizations.MeetingMADAdditive.Fragmented
import Formalizations.MeetingMADAdditive.Exclusion

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open InfinitaryCombinatorics.MADTheory
open scoped NNReal ENNReal

noncomputable abbrev rowIndex {C : RowSystem} (P : NaturalPartition C) (i : ℕ) : ℕ :=
  (partitionEquiv P i).val.1

theorem rowIndex_mem {C : RowSystem} (P : NaturalPartition C) (i : ℕ) :
    i ∈ C (rowIndex P i) := (partitionEquiv P i).property

theorem rowIndex_eq_of_mem {C : RowSystem} (P : NaturalPartition C) {i n : ℕ}
    (h : i ∈ C n) : rowIndex P i = n :=
  P.unique (rowIndex_mem P i) h

/-- Each point in the actual n-th block receives reciprocal weight of
the same positive integer width t_n. -/
noncomputable def rowWeight {C : RowSystem} (P : NaturalPartition C)
    (t : ℕ → ℕ) (i : ℕ) : ℝ≥0 :=
  (t (rowIndex P i) : ℝ≥0)⁻¹

theorem rowWeight_pos {C : RowSystem} (P : NaturalPartition C) {t : ℕ → ℕ}
    (ht : ∀ n, 0 < t n) (i : ℕ) : 0 < rowWeight P t i := by
  unfold rowWeight
  exact inv_pos.mpr (by exact_mod_cast ht (rowIndex P i))

theorem rowWeight_in_row {C : RowSystem} (P : NaturalPartition C) (t : ℕ → ℕ)
    {n i : ℕ} (hi : i ∈ C n) : rowWeight P t i = (t n : ℝ≥0)⁻¹ := by
  rw [rowWeight,rowIndex_eq_of_mem P hi]

/-- Escape to large row index along the usual natural enumeration;
only finitely many physical points lie in the finite prefix of rows. -/
theorem rowIndex_tail {C : RowSystem} (P : NaturalPartition C) (N : ℕ) :
    ∃ B, ∀ i ≥ B, N ≤ rowIndex P i := by
  let E := ⋃ n ∈ Set.Iio N, (↑(C n) : Set ℕ)
  have hE : E.Finite := (finite_lt_nat N).biUnion (fun n _ => (C n).finite_toSet)
  obtain ⟨B,hB⟩ := hE.bddAbove
  refine ⟨B+1,fun i hi => ?_⟩
  by_contra! h
  have hm : i ∈ E := mem_iUnion₂.mpr ⟨rowIndex P i,h,rowIndex_mem P i⟩
  exact (Nat.not_le_of_gt hi) (hB hm)

theorem rowWeight_tail_lt {C : RowSystem} (P : NaturalPartition C) {t : ℕ → ℕ}
    (ht : ∀ n, 0 < t n) (hg : ∀ k, ∃ N, ∀ n ≥ N, k ≤ t n)
    {ε : ℝ≥0} (he : 0 < ε) : ∃ B, ∀ i ≥ B, rowWeight P t i < ε := by
  obtain ⟨k,hk⟩ := threshold_tail_lt 1 he
  obtain ⟨N,hN⟩ := hg (k+1)
  obtain ⟨B,hB⟩ := rowIndex_tail P N
  refine ⟨B,fun i hi => ?_⟩
  have hl : k+1 ≤ t (rowIndex P i) := hN _ (hB i hi)
  have hden : (k : ℝ≥0)+1 ≤ (t (rowIndex P i) : ℝ≥0) := by exact_mod_cast hl
  have hpos : 0 < (t (rowIndex P i) : ℝ≥0) := by exact_mod_cast ht (rowIndex P i)
  have hle : (t (rowIndex P i) : ℝ≥0)⁻¹ ≤ ((k : ℝ≥0)+1)⁻¹ :=
    (inv_le_inv₀ hpos (by positivity : 0 < (k : ℝ≥0)+1)).mpr hden
  exact hle.trans_lt (by simpa [threshold,one_div] using hk k le_rfl)

theorem rowWeight_tall {C : RowSystem} (P : NaturalPartition C) {t : ℕ → ℕ}
    (ht : ∀ n, 0 < t n) (hg : ∀ k, ∃ N, ∀ n ≥ N, k ≤ t n) :
    Tall (summableIdeal (rowWeight P t)) := by
  apply (summable_tall_iff _).mpr
  intro ε he
  by_cases h : ε = ∞
  · exact ⟨0,fun _ _ => h.symm ▸ le_top⟩
  · have hpos : 0 < ε.toNNReal := ENNReal.toNNReal_pos he.ne' h
    obtain ⟨B,hB⟩ := rowWeight_tail_lt P ht hg hpos
    refine ⟨B,fun i hi => ?_⟩
    have hle := ENNReal.coe_le_coe.mpr (hB i hi).le
    rwa [ENNReal.coe_toNNReal h] at hle

theorem rawPart_card_eq_filter (C : RowSystem) (X : Set ℕ) (n : ℕ) :
    (rawPart C X n).card = (by classical exact ((C n).filter (fun i => i ∈ X)).card) := by
  classical
  have he : (rawPart C X n).image Subtype.val = (C n).filter (fun i => i ∈ X) := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨p.property,mem_rawPart.mp hp⟩
    · intro hi
      obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_image.mpr ⟨⟨i,hc⟩,mem_rawPart.mpr hx,rfl⟩
  rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]

/-- A native summable-small X has (eventually) at most t_n literal
points from row n: use its actual finite-tail mass ≤ 1 and the common
weight 1/t_n on that row. No generic positive escape is used. -/
theorem rowWeight_small_eventual_width {C : RowSystem} (P : NaturalPartition C)
    {t : ℕ → ℕ} (ht : ∀ n,0 < t n) {X : Set ℕ}
    (hX : (summableIdeal (rowWeight P t)).Small (· ∈ X)) :
    ∃ N, ∀ n ≥ N, (rawPart C X n).card ≤ t n := by
  classical
  let v := rowWeight P t
  have he : (weight_submeasure v).exh.Small (· ∈ X) := by
    rw [← summable_eq_exh]
    exact hX
  obtain ⟨K,hK⟩ := he 1 zero_lt_one
  let D : Set ℕ := rowIndex P '' Set.Iio K
  have hD : D.Finite := (finite_lt_nat K).image _
  obtain ⟨B,hB⟩ := hD.bddAbove
  refine ⟨B+1,fun n hn => ?_⟩
  have htail (i : ℕ) (hi : i ∈ C n) : K ≤ i := by
    by_contra! hl
    have hm : n ∈ D := ⟨i,hl,rowIndex_eq_of_mem P hi⟩
    exact (Nat.not_le_of_gt hn) (hB hm)
  let Q := (C n).filter (fun i => i ∈ X)
  have hsub : (↑Q : Set ℕ) ⊆ X \ Set.Iio K := by
    intro i hi
    obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hi
    exact ⟨hx,not_lt_of_ge (htail i hc)⟩
  have hweight : weight v (↑Q : Set ℕ) ≤ 1 :=
    ((weight_submeasure v).mono hsub).trans hK
  rw [finite_weight_eq] at hweight
  have hf : (∑ i ∈ Q, v i : ℝ≥0) = (Q.card : ℝ≥0) * (t n : ℝ≥0)⁻¹ := by
    calc
      _ = ∑ i ∈ Q, (t n : ℝ≥0)⁻¹ :=
        Finset.sum_congr rfl (fun i hi => rowWeight_in_row P t (Finset.mem_filter.mp hi).1)
      _ = _ := by simp [nsmul_eq_mul]
  have hc : (∑ i ∈ Q, v i : ℝ≥0) ≤ 1 := by
    apply ENNReal.coe_le_coe.mp
    have ec : ((∑ i ∈ Q, v i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ Q, (v i : ℝ≥0∞) := by norm_cast
    rw [ec,ENNReal.coe_one]
    exact hweight
  rw [hf,← div_eq_mul_inv] at hc
  have hpos : 0 < (t n : ℝ≥0) := by exact_mod_cast ht n
  have hcard : (Q.card : ℝ≥0) ≤ (t n : ℝ≥0) := by
    simpa only [one_mul] using (div_le_iff₀ hpos).mp hc
  rw [rawPart_card_eq_filter]
  exact_mod_cast hcard

/-- All proper tall gradually fragmented ideals admit a LITERAL
proper tall summable subideal on the original naturals. -/
theorem gradually_fragmented_summable_subideal {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hp : (fragmentedIdeal φ).IsProper)
    (ht : Tall (fragmentedIdeal φ)) (hg : GraduallyFragmented φ) :
    ∃ v : ℕ → ℝ≥0, (∀ i, 0 < v i) ∧ (summableIdeal v).IsProper ∧
      Tall (summableIdeal v) ∧
      KatetovMap (summableIdeal v) (fragmentedIdeal φ) id := by
  obtain ⟨M,t,hpos,hgrow,N,hwidth⟩ := gradual_width_schedule (gradual_finite_width P ht hg)
  let v := rowWeight P t
  have include' : KatetovMap (summableIdeal v) (fragmentedIdeal φ) id := by
    classical
    intro X hX
    obtain ⟨B,hB⟩ := rowWeight_small_eventual_width P hpos hX
    let top (n : ℕ) := φ.value n (C n).attach
    let K := (Finset.range (max N B)).sup top
    refine ⟨max (M : ℝ≥0) K,fun n => ?_⟩
    change φ.value n (rawPart C X n) ≤ _
    by_cases hn : max N B ≤ n
    · exact (hwidth n ((le_max_left _ _).trans hn) _ (hB n ((le_max_right _ _).trans hn))).trans
        (le_max_left _ _)
    · apply ((φ.mono n (Finset.filter_subset _ _)).trans ?_).trans (le_max_right _ _)
      exact Finset.le_sup (f := top) (Finset.mem_range.mpr (lt_of_not_ge hn))
  have hvproper : (summableIdeal v).IsProper := by
    intro h
    apply hp
    have e := include' univ h
    simpa only [preimage_univ,Set.mem_univ] using e
  exact ⟨v,rowWeight_pos P hpos,hvproper,rowWeight_tall P hpos hgrow,include'⟩

/-- The exact pure negative-side receiver used with the external
all-tall-summable reduction theorem. The argument does not assert
any forcing-model endpoint. -/
theorem gradually_fragmented_all_reductions {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hp : (fragmentedIdeal φ).IsProper) (ht : Tall (fragmentedIdeal φ))
    (hg : GraduallyFragmented φ) {A : Set (Set ℕ)}
    (reduce : ∀ v : ℕ → ℝ≥0, Tall (summableIdeal v) →
      (summableIdeal v).IsProper → Katetov (generatedIdeal A) (summableIdeal v)) :
    Katetov (generatedIdeal A) (fragmentedIdeal φ) := by
  obtain ⟨v,_,hproper,htall,hmap⟩ := gradually_fragmented_summable_subideal P hp ht hg
  exact (reduce v htall hproper).trans ⟨id,hmap⟩

end Formalizations.MeetingMADAdditive