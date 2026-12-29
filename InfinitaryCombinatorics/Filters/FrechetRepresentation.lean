import InfinitaryCombinatorics.Filters.FrechetRows
import InfinitaryCombinatorics.Filters.Borel

/-! A concrete lower semicontinuous submeasure for every row ideal.
The representation is built from the rows and does not require a
general representation theorem for analytic P-ideals. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- The cofinite trace on the specified support, in filter notation. -/
theorem IsSubmeasure.double_orthogonal_exh_iff_tendsto {φ : Set ℕ → ℝ≥0∞}
    (h : IsSubmeasure φ) (hl : LowerSC φ) (s : Set ℕ) :
    h.exh.orthogonal.orthogonal.Small (· ∈ s) ↔
      Tendsto (fun i => φ {i}) (atTop ⊓ principal s) (𝓝 0) := by
  rw [h.double_orthogonal_exh_iff hl]
  constructor
  · intro hs
    refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge zero_le ha).elim,fun ε he => ?_⟩
    obtain ⟨δ,hd,lt⟩ := exists_between he
    obtain ⟨b,hb⟩ := (hs δ hd).bddAbove
    rw [eventually_inf_principal,eventually_atTop]
    refine ⟨b+1,fun i hi his => ?_⟩
    exact lt_of_le_of_lt (le_of_not_gt (fun hgt =>
      (Nat.not_succ_le_self b) (hi.trans (hb ⟨his,hgt⟩)))) lt
  · intro ht ε he
    have ev := (tendsto_order.mp ht).2 ε he
    rw [eventually_inf_principal,eventually_atTop] at ev
    obtain ⟨n,hn⟩ := ev
    apply (finite_lt_nat n).subset
    exact fun i hi => lt_of_not_ge fun l => (hn i l hi.1).not_ge hi.2.le

variable (r : ℕ → ℕ)

/-- Every member of row k has weight 1/(k+1). A set is measured by
the supremum of its weights. -/
noncomputable def rowSup (s : Set ℕ) : ℝ≥0∞ :=
  ⨆ i ∈ s, ((r i + 1 : ℕ) : ℝ≥0∞)⁻¹

theorem le_rowSup {s : Set ℕ} {i : ℕ} (hi : i ∈ s) :
    ((r i + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ rowSup r s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem rowSup_singleton (i : ℕ) :
    rowSup r {i} = ((r i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [rowSup]

theorem rowSup_submeasure : IsSubmeasure (rowSup r) where
  empty := by simp [rowSup]
  mono := fun _ _ hs => iSup_le fun _ => iSup_le fun hi => le_rowSup r (hs hi)
  union s t := iSup_le fun _ => iSup_le fun hi => hi.elim
    (fun h => le_add_right (le_rowSup r h)) (fun h => le_add_left (le_rowSup r h))
  singleton i := by rw [rowSup_singleton]; simp

theorem rowSup_lsc : LowerSC (rowSup r) := by
  intro s x hx
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [← rowSup_singleton]
  exact hx _ (singleton_subset_iff.mpr hi) (finite_singleton i)

theorem rowSup_exh : (rowSup_submeasure r).exh = finiteByRows r := by
  apply PcfProject.Ideal.ext
  intro s
  constructor
  · intro hs k
    have pos := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1))
    obtain ⟨ε,he,lt⟩ := exists_between pos
    obtain ⟨n,hn⟩ := hs ε he
    apply (finite_lt_nat n).subset
    rintro i ⟨his,hi⟩
    by_contra hge
    have le := le_rowSup r (show i ∈ {i | s i} \ Iio n from ⟨his,hge⟩)
    rw [hi] at le
    exact lt.not_ge (le.trans hn)
  · intro hs ε he
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 ε he)
    obtain ⟨b,hb⟩ := ((finite_lt_nat n).biUnion (fun k _ => hs k)).bddAbove
    refine ⟨b+1,iSup_le fun i => iSup_le fun hi => ?_⟩
    have hle : n ≤ r i := by
      apply le_of_not_gt
      intro hlt
      exact hi.2 (Nat.lt_succ_of_le (hb (mem_iUnion₂.mpr ⟨r i,hlt,hi.1,rfl⟩)))
    exact (hn _ (Nat.le_succ_of_le hle)).le

/-- An orthogonal set is supported on finitely many rows. The row
submeasure detects the large indices by arbitrarily small weights. -/
theorem orthogonal_finiteByRows_iff (s : Set ℕ) :
    (finiteByRows r).orthogonal.Small (· ∈ s) ↔ (r '' s).Finite := by
  constructor
  · intro hs
    rw [← rowSup_exh] at hs
    obtain ⟨ε,he,hf⟩ := ((rowSup_submeasure r).orthogonal_exh_iff (rowSup_lsc r) s).mp hs
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 ε he)
    apply ((finite_lt_nat n).union (hf.image r)).subset
    rintro _ ⟨i,hi,rfl⟩
    rcases lt_or_ge (r i) n with lt|le
    · exact Or.inl lt
    exact Or.inr ⟨i,⟨hi,by rw [rowSup_singleton]; exact (hn _ (Nat.le_succ_of_le le)).le⟩,rfl⟩
  · intro hf a ha
    apply (hf.biUnion (fun k _ => ha k)).subset
    exact fun i hi => mem_iUnion₂.mpr ⟨r i,mem_image_of_mem _ hi.1,hi.2,rfl⟩

theorem finiteByRows_pIdeal : PIdeal (finiteByRows r) := by
  rw [← rowSup_exh]
  exact (rowSup_submeasure r).pIdeal_exh (rowSup_lsc r)

theorem finiteByRows_borel : MeasurableSet (codes (finiteByRows r)) := by
  rw [← rowSup_exh]
  exact (rowSup_submeasure r).exh_borel (rowSup_lsc r)

theorem finiteByRows_analytic_pIdeal :
    AnalyticSet (codes (finiteByRows r)) ∧ AnalyticSet ((codes (finiteByRows r))ᶜ) ∧
      PIdeal (finiteByRows r) := by
  rw [← rowSup_exh]
  exact (rowSup_submeasure r).exh_analytic_pIdeal (rowSup_lsc r)

/-- Characterization with a lower semicontinuous exhaustion
presentation supplied on the left and constructed on the right. -/
theorem frechet_and_exh_iff_finiteByRows (J : SetIdeal ℕ) :
    (Frechet J ∧ ∃ φ : Set ℕ → ℝ≥0∞, ∃ h : IsSubmeasure φ, LowerSC φ ∧ J = h.exh) ↔
    ∃ q : ℕ → ℕ, J = finiteByRows q := by
  constructor
  · rintro ⟨hf,φ,h,hl,rfl⟩
    exact (h.frechet_exh_iff_finiteByRows hl).mp hf
  · rintro ⟨q,rfl⟩
    exact ⟨finiteByRows_frechet q,rowSup q,rowSup_submeasure q,rowSup_lsc q,(rowSup_exh q).symm⟩

end InfinitaryCombinatorics.SetIdeal
