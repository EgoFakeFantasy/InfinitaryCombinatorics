import Formalizations.MeetingMADAdditive.Gradual

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

/-- If the singleton norms are bounded, every infinite set has an
infinite small selector of distinct actual rows. -/
theorem fragmented_bounded_tall {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C}
    (h : ∃ M : ℝ≥0, ∀ i, pointNorm P φ i ≤ M) :
    Tall (fragmentedIdeal φ) := by
  classical
  obtain ⟨M,hM⟩ := h
  intro X hi
  let r := rowIndex P
  let S : Set ℕ := r '' X
  have hS : S.Infinite := by
    intro hfin
    apply hi
    apply (hfin.biUnion (fun n _ => (C n).finite_toSet)).subset
    intro i hi
    exact mem_biUnion (mem_image_of_mem r hi) (rowIndex_mem P i)
  have chooseP (n : S) : ∃ i ∈ X, r i = n.val := n.property
  choose p hp hr using chooseP
  have hinj : Function.Injective p := by
    intro n m e
    apply Subtype.ext
    exact (hr n).symm.trans ((congrArg r e).trans (hr m))
  let Y : Set ℕ := range p
  let : Infinite S := hS.to_subtype
  have hiY : Y.Infinite := infinite_range_of_injective hinj
  have hsub : Y ⊆ X := range_subset_iff.mpr hp
  have hrow : ∀ a ∈ Y, ∀ b ∈ Y, r a = r b → a = b := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    have e : i = j := Subtype.ext ((hr i).symm.trans (he.trans (hr j)))
    rw [e]
  refine ⟨Y,hsub,hiY,⟨M,fun n => ?_⟩⟩
  change φ.value n (rawPart C Y n) ≤ M
  by_cases hE : rawPart C Y n = ∅
  · rw [hE,φ.empty]
    exact zero_le
  · obtain ⟨x,hx⟩ := Finset.ne_empty_iff_nonempty.mp hE
    have hsingle : rawPart C Y n ⊆ {x} := by
      intro y hy
      apply Finset.mem_singleton.mpr
      apply Subtype.ext
      exact hrow y.val (mem_rawPart.mp hy) x.val (mem_rawPart.mp hx)
        ((rowIndex_eq_of_mem P y.property).trans (rowIndex_eq_of_mem P x.property).symm)
    exact (φ.mono n hsingle).trans (by rw [← pointNorm_at_row P φ n x]; exact hM _)

/-- Tallness is exactly bounded singleton norm for any finite-row
submeasure presentation, not only additive ones. -/
theorem fragmented_tall_iff_bounded {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} :
    Tall (fragmentedIdeal φ) ↔ ∃ M : ℝ≥0, ∀ i, pointNorm P φ i ≤ M := by
  refine ⟨?_,fragmented_bounded_tall P⟩
  intro ht
  obtain ⟨k,hk⟩ := fragmented_tall_singleton_bound P ht
  refine ⟨(k : ℝ≥0),fun i => ?_⟩
  exact hk ((partitionEquiv P i).val.1) (rowVertex (partitionEquiv P i))

/-- Non-tall fragmented ideals reduce literally to Fin by selecting
singletons of arbitrarily large finite submeasure. -/
theorem fragmented_nontall_katetov_fin {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (h : ¬ Tall (fragmentedIdeal φ)) :
    Katetov (fragmentedIdeal φ) (finiteSet ℕ) := by
  classical
  have hn : ¬ ∃ M : ℝ≥0, ∀ i, pointNorm P φ i ≤ M :=
    fun hb => h (fragmented_bounded_tall P hb)
  push Not at hn
  choose f hf using fun n : ℕ => hn (n : ℝ≥0)
  refine ⟨f,fun X hX => ?_⟩
  obtain ⟨M,hM⟩ := fragmented_small_point_bound P hX
  obtain ⟨K,hK⟩ := exists_nat_gt M
  change (f ⁻¹' X).Finite
  apply (finite_lt_nat K).subset
  intro n hn
  exact_mod_cast ((hf n).trans_le (hM _ hn)).trans hK

/-- For proper gradually fragmented ideals the tall side is exactly
the tall summable lower-cone side. In that case the reduction is
the literal identity map by the stronger subideal theorem. -/
theorem gradually_fragmented_tall_iff_summableBelow {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hp : (fragmentedIdeal φ).IsProper) (hg : GraduallyFragmented φ) :
    Tall (fragmentedIdeal φ) ↔ SummableBelow (fragmentedIdeal φ) := by
  constructor
  · intro ht
    obtain ⟨v,hpos,hpv,htv,hmap⟩ := gradually_fragmented_summable_subideal P hp ht hg
    exact ⟨v,hpos,hpv,htv,id,hmap⟩
  · intro hs
    by_contra h
    exact summableBelow_incompatible_edFin hs
      ((fragmented_nontall_katetov_fin P h).trans fin_katetov_edFin)

theorem gradually_fragmented_dichotomy {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hp : (fragmentedIdeal φ).IsProper) (hg : GraduallyFragmented φ) :
    (Katetov (fragmentedIdeal φ) edFinIdeal ∨ SummableBelow (fragmentedIdeal φ)) ∧
    ¬ (Katetov (fragmentedIdeal φ) edFinIdeal ∧ SummableBelow (fragmentedIdeal φ)) := by
  classical
  refine ⟨?_,fun h => summableBelow_incompatible_edFin h.2 h.1⟩
  by_cases ht : Tall (fragmentedIdeal φ)
  · exact Or.inr ((gradually_fragmented_tall_iff_summableBelow P hp hg).mp ht)
  · exact Or.inl ((fragmented_nontall_katetov_fin P ht).trans fin_katetov_edFin)

/-- The exact upper-cone characterization in terms of ordinary
tallness, on the original physical domain. -/
theorem gradually_fragmented_edFin_iff_nontall {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hp : (fragmentedIdeal φ).IsProper) (hg : GraduallyFragmented φ) :
    Katetov (fragmentedIdeal φ) edFinIdeal ↔ ¬ Tall (fragmentedIdeal φ) := by
  refine ⟨fun h ht => ?_,fun h =>
    (fragmented_nontall_katetov_fin P h).trans fin_katetov_edFin⟩
  exact summableBelow_incompatible_edFin
    ((gradually_fragmented_tall_iff_summableBelow P hp hg).mp ht) h

end Formalizations.MeetingMADAdditive