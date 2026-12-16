import InfinitaryCombinatorics.Filters.Preservation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! Lower semicontinuous submeasures on ω. We use the finite-subset
criterion for lower semicontinuity and identify it with approximation
by initial segments. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter
open scoped ENNReal NNReal

structure IsSubmeasure (φ : Set ℕ → ℝ≥0∞) : Prop where
  empty : φ ∅ = 0
  mono : Monotone φ
  union : ∀ a b, φ (a ∪ b) ≤ φ a + φ b
  singleton : ∀ n, φ {n} ≠ ∞

variable {φ : Set ℕ → ℝ≥0∞}

def LowerSC (φ : Set ℕ → ℝ≥0∞) :=
  ∀ a r, (∀ t ⊆ a, Set.Finite t → φ t ≤ r) → φ a ≤ r

namespace IsSubmeasure
variable (h : IsSubmeasure φ)

include h in
theorem lsc_iff : LowerSC φ ↔ ∀ a, φ a = ⨆ n : ℕ, φ (a ∩ Iio n) := by
  constructor
  · intro hl a
    refine le_antisymm (hl a _ ?_) (iSup_le fun _ => h.mono inter_subset_left)
    intro t ht hf
    obtain ⟨n,hn⟩ := hf.bddAbove
    exact (h.mono (show t ⊆ a ∩ Iio (n+1) from fun _ e =>
      ⟨ht e,Nat.lt_succ_of_le (hn e)⟩)).trans (le_iSup (fun k : ℕ => φ (a ∩ Iio k)) (n+1))
  · intro he a r hr
    rw [he]
    exact iSup_le fun n => hr _ inter_subset_left ((finite_lt_nat n).subset inter_subset_right)

include h in
theorem finset_union (s : ℕ → Set ℕ) (I : Finset ℕ) :
    φ (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, φ (s i) := by
  induction I using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    exact (h.union _ _).trans (add_le_add le_rfl ih)

include h in
theorem countable_union (hl : LowerSC φ) (s : ℕ → Set ℕ) :
    φ (⋃ i, s i) ≤ ∑' i, φ (s i) := by
  refine hl _ _ (fun t ht hf => ?_)
  obtain ⟨I,hI,he⟩ := finite_subset_iUnion hf ht
  have e : t ⊆ ⋃ i ∈ hI.toFinset, s i := by simpa using he
  exact (h.mono e).trans ((h.finset_union s _).trans (ENNReal.sum_le_tsum _))

def fin : SetIdeal ℕ where
  Small a := φ {x | a x} ≠ ∞
  empty_small := by rw [show {x : ℕ | False} = ∅ from rfl,h.empty]; exact ENNReal.zero_ne_top
  subset_small ha e := ne_top_of_le_ne_top ha (h.mono (fun x => e x))
  union_small ha hb := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) (h.union _ _)

def exh : SetIdeal ℕ where
  Small a := ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, φ ({x | a x} \ Iio n) ≤ ε
  empty_small := by
    intro ε he
    exact ⟨0,by simp [h.empty]⟩
  subset_small := by
    intro b a hb e ε he
    obtain ⟨n,hn⟩ := hb ε he
    exact ⟨n,(h.mono (show {x | a x} \ Iio n ⊆ {x | b x} \ Iio n from fun x hx => ⟨e x hx.1,hx.2⟩)).trans hn⟩
  union_small := by
    intro a b ha hb ε he
    obtain ⟨m,hm⟩ := ha (ε/2) (ENNReal.half_pos he.ne')
    obtain ⟨n,hn⟩ := hb (ε/2) (ENNReal.half_pos he.ne')
    refine ⟨max m n,?_⟩
    apply le_trans _ ((add_le_add hm hn).trans_eq (ENNReal.add_halves _))
    apply le_trans _ (h.union _ _)
    apply h.mono
    intro x hx
    exact hx.1.elim (fun e => Or.inl ⟨e,fun l => hx.2 (Nat.lt_of_lt_of_le l (le_max_left m n))⟩)
      (fun e => Or.inr ⟨e,fun l => hx.2 (Nat.lt_of_lt_of_le l (le_max_right m n))⟩)

theorem finite_exh {s : Set ℕ} (hs : s.Finite) : h.exh.Small (· ∈ s) := by
  intro ε he
  obtain ⟨n,hn⟩ := hs.bddAbove
  have sub : s ⊆ Iio (n+1) := fun _ e => Nat.lt_succ_of_le (hn e)
  exact ⟨n+1,by change φ (s \ Iio (n+1)) ≤ ε; rw [diff_eq_empty.mpr sub,h.empty]; exact he.le⟩

theorem exh_fin {s : Set ℕ} (hs : h.exh.Small (· ∈ s)) : h.fin.Small (· ∈ s) := by
  obtain ⟨n,hn⟩ := hs 1 zero_lt_one
  have fi : h.fin.Small (· ∈ (Iio n : Set ℕ)) := by
    have hall (t : Set ℕ) (ht : t.Finite) : h.fin.Small (· ∈ t) := by
      induction t, ht using Set.Finite.induction_on with
      | empty => exact h.fin.empty_small
      | @insert i t _ _ ih =>
        rw [← singleton_union]
        exact h.fin.union_small (h.singleton i) ih
    exact hall _ (finite_lt_nat n)
  have tail : h.fin.Small (· ∈ (s \ Iio n : Set ℕ)) := ne_top_of_le_ne_top ENNReal.one_ne_top hn
  exact h.fin.subset_small (h.fin.union_small fi tail) (fun x hx =>
    (em (x < n)).elim Or.inl (fun l => Or.inr ⟨hx,l⟩))

theorem sum_exh (hl : LowerSC φ) (s : ℕ → Set ℕ) (hs : ∀ i, h.exh.Small (· ∈ s i))
    (hf : (∑' i, φ (s i)) ≠ ∞) : h.exh.Small (· ∈ (⋃ i, s i : Set ℕ)) := by
  intro ε he
  have hp := ENNReal.half_pos he.ne'
  obtain ⟨n,hn⟩ := ((tendsto_order.mp
    (ENNReal.tendsto_sum_nat_add (fun i => φ (s i)) hf)).2 _ hp).exists
  have head (n : ℕ) : h.exh.Small (· ∈ (⋃ i ∈ Finset.range n, s i : Set ℕ)) := by
    induction n with
    | zero =>
      rw [show (⋃ i ∈ Finset.range 0, s i) = ∅ by simp]
      exact h.exh.empty_small
    | succ n ih =>
      rw [Finset.range_add_one,Finset.set_biUnion_insert]
      exact h.exh.union_small (hs _) ih
  obtain ⟨m,hm⟩ := head n (ε/2) hp
  have ht := (h.countable_union hl (fun j => s (j+n))).trans hn.le
  refine ⟨m,le_trans ?_ ((add_le_add hm ht).trans_eq (ENNReal.add_halves _))⟩
  apply le_trans _ (h.union _ _)
  apply h.mono
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rcases lt_or_ge i n with l|l
  · exact Or.inl ⟨mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr l,hi⟩,hx'⟩
  · exact Or.inr (mem_iUnion.mpr ⟨i-n,by rwa [Nat.sub_add_cancel l]⟩)

theorem pIdeal_exh (hl : LowerSC φ) : PIdeal h.exh := by
  intro s hs
  obtain ⟨w,hw,hf⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose n hn using fun i => hs i (w i) (ENNReal.coe_pos.mpr (hw i))
  let t (i : ℕ) := s i \ Iio (n i)
  have ht (i) : h.exh.Small (· ∈ t i) := h.exh.subset_small (hs i) (fun _ e => e.1)
  have hl' : (∑' i, φ (t i)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum hn).trans_lt (hf.trans ENNReal.one_lt_top)).ne
  refine ⟨_,h.sum_exh hl t ht hl',fun i => ?_⟩
  apply (finite_lt_nat (n i)).subset
  intro x hx
  by_contra he
  exact hx.2 (mem_iUnion.mpr ⟨i,hx.1,he⟩)

theorem tall_exh_iff (hl : LowerSC φ) :
    Tall h.exh ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, ∀ i ≥ n, φ {i} ≤ ε := by
  constructor
  · intro ht ε he
    by_contra! hn
    let s := {i | ε < φ {i}}
    have hi : s.Infinite := by
      intro hf
      obtain ⟨m,hm⟩ := hf.bddAbove
      obtain ⟨i,l,hi⟩ := hn (m+1)
      exact (Nat.not_succ_le_self _) (l.trans (hm hi))
    obtain ⟨a,ha,hai,he'⟩ := ht s hi
    obtain ⟨m,hm⟩ := he' ε he
    obtain ⟨x,hx,l⟩ := Invariants.infinite_tail_point hai m
    exact (ha hx : ε < φ {x}).not_ge
      ((h.mono (show {x} ⊆ a \ Iio m from singleton_subset_iff.mpr ⟨hx,not_lt.mpr l⟩)).trans hm)
  · intro ht s hs
    obtain ⟨w,hw,hf⟩ := ENNReal.exists_pos_sum_of_countable
      (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
    choose n hn using fun i => ht (w i) (ENNReal.coe_pos.mpr (hw i))
    choose f hm he using fun i => Invariants.infinite_tail_point hs (max i (n i))
    have hu : (range f).Infinite := by
      intro hf'
      obtain ⟨b,hb⟩ := hf'.bddAbove
      exact (Nat.not_succ_le_self b)
        (((le_max_left _ _).trans (he (b+1))).trans (hb (mem_range_self _)))
    refine ⟨range f,range_subset_iff.mpr hm,hu,?_⟩
    have hsum : (∑' i, φ {f i}) ≠ ∞ :=
      ((ENNReal.tsum_le_tsum (fun i => hn i _ ((le_max_right _ _).trans (he i)))).trans_lt
        (hf.trans ENNReal.one_lt_top)).ne
    have hsmall := h.sum_exh hl (fun i => {f i}) (fun _ => h.finite_exh (finite_singleton _)) hsum
    exact h.exh.subset_small hsmall (by
      rintro _ ⟨i,rfl⟩
      exact mem_iUnion.mpr ⟨i,rfl⟩)

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
