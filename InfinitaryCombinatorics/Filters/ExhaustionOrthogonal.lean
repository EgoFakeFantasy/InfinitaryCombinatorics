import InfinitaryCombinatorics.Filters.Summable
import InfinitaryCombinatorics.Filters.Constructions

/-! Orthogonals of exhaustion ideals depend only on singleton values.
Sets in the double orthogonal are exactly those on which the singleton
values tend to zero along the cofinite filter. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal NNReal

theorem orthogonal_triple {X : Type*} (J : SetIdeal X) :
    J.orthogonal.orthogonal.orthogonal = J.orthogonal := by
  apply PcfProject.Ideal.ext
  intro s
  constructor
  · intro hs a ha
    exact hs a fun b hb => (hb a ha).subset fun _ hi => ⟨hi.2,hi.1⟩
  · intro hs a ha
    exact (ha _ hs).subset fun _ hi => ⟨hi.2,hi.1⟩

namespace IsSubmeasure
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

/-- A set is orthogonal to the exhaustion ideal iff its singleton values
are bounded away from zero outside a finite set. -/
theorem orthogonal_exh_iff (hl : LowerSC φ) (s : Set ℕ) :
    h.exh.orthogonal.Small (· ∈ s) ↔
      ∃ ε : ℝ≥0∞, 0 < ε ∧ {i ∈ s | φ {i} ≤ ε}.Finite := by
  constructor
  · intro ho
    by_contra hn
    have hi (ε : ℝ≥0∞) (he : 0 < ε) : {i ∈ s | φ {i} ≤ ε}.Infinite :=
      fun hf => hn ⟨ε,he,hf⟩
    obtain ⟨w,hw,hf⟩ := ENNReal.exists_pos_sum_of_countable
      (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
    choose f hm he using fun i =>
      Invariants.infinite_tail_point (hi (w i) (ENNReal.coe_pos.mpr (hw i))) i
    have hu : (range f).Infinite := by
      intro hfin
      obtain ⟨b,hb⟩ := hfin.bddAbove
      exact (Nat.not_succ_le_self b) ((he (b+1)).trans (hb (mem_range_self _)))
    have hle : (fun i => φ {f i}) ≤ fun i => (w i : ℝ≥0∞) := fun i => (hm i).2
    have hsum : (∑' i, φ {f i}) ≠ ∞ :=
      ((tsum_le_tsum hle).trans_lt (hf.trans ENNReal.one_lt_top)).ne
    have hs := h.sum_exh hl (fun i => {f i}) (fun _ => h.finite_exh (finite_singleton _)) hsum
    apply hu
    apply (ho _ hs).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨(hm i).1,mem_iUnion.mpr ⟨i,rfl⟩⟩
  · rintro ⟨ε,he,hf⟩ a ha
    obtain ⟨n,hn⟩ := ha ε he
    apply ((finite_lt_nat n).union hf).subset
    rintro i ⟨his,hia⟩
    by_cases hi : i < n
    · exact Or.inl hi
    exact Or.inr ⟨his,(h.mono
      (show {i} ⊆ a \ Iio n from singleton_subset_iff.mpr ⟨hia,hi⟩)).trans hn⟩

theorem double_orthogonal_exh_iff (hl : LowerSC φ) (s : Set ℕ) :
    h.exh.orthogonal.orthogonal.Small (· ∈ s) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → {i ∈ s | ε < φ {i}}.Finite := by
  constructor
  · intro hs ε he
    apply hs {i | ε < φ {i}}
    apply (h.orthogonal_exh_iff hl _).mpr
    refine ⟨ε,he,finite_empty.subset ?_⟩
    exact fun _ e => (not_lt_of_ge e.2 e.1).elim
  · intro hs a ha
    obtain ⟨ε,he,hf⟩ := (h.orthogonal_exh_iff hl a).mp ha
    apply ((hs ε he).union hf).subset
    rintro i ⟨his,hia⟩
    exact (lt_or_ge ε (φ {i})).imp (fun hi => ⟨his,hi⟩) (fun hi => ⟨hia,hi⟩)

theorem frechet_exh_iff (hl : LowerSC φ) :
    h.exh.Frechet ↔ ∀ s : Set ℕ, h.exh.Small (· ∈ s) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → {i ∈ s | ε < φ {i}}.Finite := by
  rw [frechet_iff_double]
  constructor
  · intro he s
    exact he ▸ h.double_orthogonal_exh_iff hl s
  · intro hs
    apply PcfProject.Ideal.ext
    intro s
    exact (h.double_orthogonal_exh_iff hl {i | s i}).trans (hs _).symm

/-- The summable ideal of the singleton weights lies inside the
exhaustion ideal, even when some of the weights vanish. -/
theorem summable_singleton_exh (hl : LowerSC φ) {s : Set ℕ}
    (hs : (summableIdeal (fun i => (φ {i}).toNNReal)).Small (· ∈ s)) :
    h.exh.Small (· ∈ s) := by
  classical
  let t (i : ℕ) : Set ℕ := if i ∈ s then {i} else ∅
  have hf (i) : (t i).Finite := by unfold t; split <;> simp
  have e (i) : φ (t i) = s.indicator (fun n => ((φ {n}).toNNReal : ℝ≥0∞)) i := by
    by_cases hi : i ∈ s
    · simp [t,hi,ENNReal.coe_toNNReal (h.singleton i)]
    · simp [t,hi,h.empty]
  have hn : (∑' i, φ (t i)) ≠ ∞ := by
    simp only [e]
    exact hs
  apply h.exh.subset_small (h.sum_exh hl t (fun i => h.finite_exh (hf i)) hn)
  intro i hi
  exact mem_iUnion.mpr ⟨i,by simp [t,hi]⟩

theorem orthogonal_summable_singleton (hl : LowerSC φ) :
    (summableIdeal (fun i => (φ {i}).toNNReal)).orthogonal = h.exh.orthogonal := by
  rw [summable_eq_exh]
  apply PcfProject.Ideal.ext
  intro s
  let w (i : ℕ) := (φ {i}).toNNReal
  have e (i) : weight w {i} = φ {i} :=
    (weight_singleton w i).trans (ENNReal.coe_toNNReal (h.singleton i))
  change (weight_submeasure w).exh.orthogonal.Small (· ∈ {i | s i}) ↔
    h.exh.orthogonal.Small (· ∈ {i | s i})
  rw [(weight_submeasure w).orthogonal_exh_iff (weight_lsc w),h.orthogonal_exh_iff hl]
  simp only [e]

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
