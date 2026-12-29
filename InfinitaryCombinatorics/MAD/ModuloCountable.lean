import InfinitaryCombinatorics.MAD.ModuloDiagonal
import InfinitaryCombinatorics.MAD.Galvin

/-! Failure of P⁺ for a P-ideal produces a countably infinite maximal
family of pairwise disjoint positive sets. The rows record the first
stage at which a point leaves a decreasing positive sequence. -/

namespace InfinitaryCombinatorics
open Set Filter Cardinal SetIdeal Invariants

namespace MADTheory
variable {J : SetIdeal ℕ}

/-- Keep only the positive first-exit rows. A positive set meeting them
all in small sets would yield a positive pseudointersection after one
application of the P-ideal property. -/
theorem exists_countable_disjoint_maximalMod_of_not_pPlus (hp : PIdeal J)
    (hn : ¬ PositivePseudointersections J) :
    ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ A.Pairwise Disjoint ∧ MaximalMod J A := by
  obtain ⟨W,hW⟩ := not_forall.mp hn
  obtain ⟨dec,hW⟩ := not_imp.mp hW
  obtain ⟨pos,none⟩ := not_imp.mp hW
  let R (n : ℕ) := {x | x ∉ W n ∧ ∀ k < n, x ∈ W k}
  let A := {a ∈ range R | Positive J a}
  have pair : A.Pairwise Disjoint := by
    rintro _ ⟨⟨i,rfl⟩,_⟩ _ ⟨⟨j,rfl⟩,_⟩ ne
    apply disjoint_left.mpr
    intro x hi hj
    rcases lt_trichotomy i j with lt|eq|gt
    · exact hi.1 (hj.2 _ lt)
    · exact ne (congrArg R eq)
    · exact hj.1 (hi.2 _ gt)
  have ad : ADMod J A := by
    refine ⟨fun _ ha => ha.2,fun a ha b hb ne => ?_⟩
    exact J.subset_small J.empty_small fun _ hx => disjoint_left.mp (pair ha hb ne) hx.1 hx.2
  have maximal : MaximalMod J A := by
    refine ⟨ad,fun s hs => ?_⟩
    by_contra miss
    have row (n : ℕ) : J.Small (· ∈ (s ∩ R n : Set ℕ)) := by
      by_contra h
      have pr : Positive J (R n) := fun hr => h (J.subset_small hr (fun _ hx => hx.2))
      exact miss ⟨R n,⟨mem_range_self n,pr⟩,h⟩
    have small (n : ℕ) : J.Small (· ∈ (s \ W n : Set ℕ)) := by
      induction n with
      | zero =>
        exact J.subset_small (row 0) fun _ hx =>
          ⟨hx.1,hx.2,fun k hk => (Nat.not_lt_zero k hk).elim⟩
      | succ n ih =>
        apply J.subset_small (J.union_small ih (row (n+1)))
        rintro x ⟨hx,ho⟩
        by_cases hm : x ∈ W n
        · exact Or.inr ⟨hx,ho,fun _ hk => dec (Nat.le_of_lt_succ hk) hm⟩
        · exact Or.inl ⟨hx,hm⟩
    obtain ⟨t,ht,err⟩ := hp (fun n => s \ W n) small
    apply none
    refine ⟨s \ t,hs.minus ht,fun n => ?_⟩
    exact (err n).subset fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
  refine ⟨A,(countable_range R).mono (fun _ ha => ha.1),?_,pair,maximal⟩
  intro hf
  have ev : ∀ᶠ n in atTop, ∀ a ∈ A, Disjoint (W n) a := by
    apply (eventually_all_finite hf).mpr
    rintro _ ⟨⟨i,rfl⟩,_⟩
    exact (eventually_ge_atTop i).mono fun _ hn =>
      disjoint_left.mpr fun _ hw hr => hr.1 (dec hn hw)
  obtain ⟨n,hn⟩ := ev.exists
  obtain ⟨a,ha,hpos⟩ := maximal.2 _ (pos n)
  exact hpos (J.subset_small J.empty_small fun _ hx => disjoint_left.mp (hn a ha) hx.1 hx.2)

theorem not_pPlus_iff_countable_maximalMod (hj : Admissible J) (hp : PIdeal J) :
    ¬ PositivePseudointersections J ↔
      ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ MaximalMod J A := by
  constructor
  · intro h
    obtain ⟨A,hc,hi,_,hm⟩ := exists_countable_disjoint_maximalMod_of_not_pPlus hp h
    exact ⟨A,hc,hi,hm⟩
  · rintro ⟨A,hc,hi,hm⟩ hplus
    have le : #A ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hc
    exact aleph0_lt_boundingNumber.not_ge ((hm.boundingNumber_le hi hj hp hplus).trans le)

theorem not_pPlus_iff_countable_disjoint_maximalMod (hj : Admissible J) (hp : PIdeal J) :
    ¬ PositivePseudointersections J ↔
      ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ A.Pairwise Disjoint ∧ MaximalMod J A :=
  ⟨exists_countable_disjoint_maximalMod_of_not_pPlus hp,
    fun ⟨A,hc,hi,_,hm⟩ => (not_pPlus_iff_countable_maximalMod hj hp).mpr ⟨A,hc,hi,hm⟩⟩

end MADTheory

namespace SetIdeal.IsSubmeasure
open MADTheory
open scoped ENNReal
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

theorem exh_not_fsigma_iff_countable_maximalMod (hl : LowerSC φ) (hj : h.exh.IsProper) :
    ¬ FSigma h.exh ↔
      ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ MaximalMod h.exh A := by
  rw [← h.exh_pPlus_iff_fsigma hl]
  exact not_pPlus_iff_countable_maximalMod
    ⟨hj,fun x => h.finite_exh (finite_singleton x)⟩ (h.pIdeal_exh hl)

theorem exh_not_fsigma_iff_countable_disjoint_maximalMod (hl : LowerSC φ) (hj : h.exh.IsProper) :
    ¬ FSigma h.exh ↔
      ∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ A.Pairwise Disjoint ∧ MaximalMod h.exh A := by
  rw [← h.exh_pPlus_iff_fsigma hl]
  exact not_pPlus_iff_countable_disjoint_maximalMod
    ⟨hj,fun x => h.finite_exh (finite_singleton x)⟩ (h.pIdeal_exh hl)

end SetIdeal.IsSubmeasure
end InfinitaryCombinatorics
