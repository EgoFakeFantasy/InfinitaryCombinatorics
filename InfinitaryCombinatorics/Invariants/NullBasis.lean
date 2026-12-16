import InfinitaryCombinatorics.Invariants.Null

namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal TopologicalSpace MeasureTheory Filter Topology
open scoped ENNReal

theorem open_sequence : ∃ U : ℕ → Set (ℕ → Bool), (∀ n, IsOpen (U n)) ∧
    ∀ s, IsOpen s → ∀ x ∈ s, ∃ i, x ∈ U i ∧ U i ⊆ s := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis (ℕ → Bool)
  obtain ⟨u,hu⟩ := countable_iff_exists_subset_range.mp hB
  classical
  refine ⟨fun i => if IsOpen (u i) then u i else ∅,fun i => ?_,?_⟩
  · dsimp only
    split
    · assumption
    · exact isOpen_empty
  · intro s hs x hx
    obtain ⟨b,hb',hx',hsub⟩ := hb.exists_subset_of_mem_open hx hs
    obtain ⟨i,rfl⟩ := hu hb'
    exact ⟨i,by simp only [if_pos (hb.isOpen hb')]; exact ⟨hx',hsub⟩⟩

theorem cof_null_le_continuum : cofinality nullIdeal ≤ 𝔠 := by
  classical
  obtain ⟨U,_,hb⟩ := open_sequence
  let decode (a : ℕ → Set ℕ) := ⋂ n, ⋃ i ∈ a n, U i
  let B := {s | s ∈ range decode ∧ nullIdeal.Small (· ∈ s)}
  have hB : Basis nullIdeal B := by
    refine ⟨fun _ h => h.2,?_⟩
    intro s hs
    change law s = 0 at hs
    have step (n : ℕ) := s.exists_isOpen_lt_of_lt (μ := law) ((2⁻¹ : ℝ≥0∞)^n)
      (by rw [hs]; exact ENNReal.pow_pos (by norm_num) _)
    choose V hv ho hm using step
    let a (n : ℕ) := {i | U i ⊆ V n}
    have hsub (n) : decode a ⊆ V n := by
      intro x hx
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
      exact (show U i ⊆ V n from hi) hx'
    refine ⟨decode a,⟨mem_range_self _,?_⟩,?_⟩
    · apply nonpos_iff_eq_zero.mp
      exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => (measure_mono (hsub n)).trans (hm n).le
    · intro x hx
      apply mem_iInter.mpr
      intro n
      obtain ⟨i,hi,hi'⟩ := hb _ (ho n) x (hv n hx)
      exact mem_iUnion₂.mpr ⟨i,hi',hi⟩
  refine (minimumSize_le hB).trans ((mk_le_mk_of_subset (show B ⊆ range decode from
    fun _ h => h.1)).trans (mk_range_le.trans ?_))
  rw [mk_arrow,lift_id,lift_id,mk_nat,mk_set_nat,continuum_power_aleph0]

end InfinitaryCombinatorics.Invariants.Cichon
