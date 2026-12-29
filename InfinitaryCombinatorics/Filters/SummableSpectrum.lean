import InfinitaryCombinatorics.Filters.SummableCoding

/-!
# The Katětov order on tall summable ideals

We realize almost containment simultaneously by inclusion, Katětov–Blass
reducibility and Katětov reducibility. This proves the summable-ideal
embedding of [Guzmán and Meza, Theorem 1](https://www.matmor.unam.mx/~oguzman/Katetovstructural.pdf#page=2).
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology
open scoped ENNReal NNReal

/-- Repetition of values of f can only reduce the weight of an image. -/
theorem weight_image_inter_le {w : ℕ → ℝ≥0} {I : Finset ℕ} {t : Set ℕ}
    {f : ℕ → ℕ} {r : ℝ≥0} (h : ∀ i ∈ I, f i ∈ t → w (f i) ≤ r) :
    weight w ((f '' (I : Set ℕ)) ∩ t) ≤ (I.card : ℝ≥0∞) * r := by
  let F (i : ℕ) := ({f i} : Set ℕ) ∩ t
  have sub : (f '' (I : Set ℕ)) ∩ t ⊆ ⋃ i ∈ I, F i := by
    rintro _ ⟨⟨i,hi,rfl⟩,ht⟩
    exact mem_iUnion₂.mpr ⟨i,hi,rfl,ht⟩
  refine ((weight_submeasure w).mono sub).trans
    (((weight_submeasure w).finset_union F I).trans ?_)
  calc
    _ ≤ ∑ _i ∈ I, (r : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold F
      by_cases ht : f i ∈ t
      · rw [singleton_inter_of_mem ht,weight_singleton]
        exact ENNReal.coe_le_coe.mpr (h i hi ht)
      · rw [singleton_inter_of_notMem ht,(weight_submeasure w).empty]
        exact zero_le
    _ = _ := by simp

namespace SummableScale

variable (S : SummableScale)

/-- The high images of all marked blocks fit into one small set. The low
images on block n are covered by the fibers indexed below its left endpoint. -/
theorem small_image_cover (A : Set ℕ) (f : ℕ → ℕ) :
    ∃ s : Set ℕ, (summableIdeal (S.code A)).Small (· ∈ s) ∧
      ∀ n ∈ marked A, ∀ k ∈ S.block n, f k ∈ Iio (S.cut n) ∪ s := by
  let T (n : ℕ) := {j | n ∈ marked A ∧ S.cut n ≤ j}
  let U (n : ℕ) := (f '' (S.block n : Set ℕ)) ∩ T n
  have hu (n : ℕ) : weight (S.code A) (U n) ≤ S.budget n := by
    have h : ∀ k ∈ S.block n, f k ∈ T n → S.code A (f k) ≤ S.rate (n+1) :=
      fun _ _ hk => S.code_le_marked A hk.1 hk.2
    refine (weight_image_inter_le h).trans ?_
    rw [S.card_block]
    exact ENNReal.coe_le_coe.mpr (S.small n)
  refine ⟨⋃ n, U n,?_,?_⟩
  · change weight (S.code A) (⋃ n, U n) ≠ ∞
    apply ne_top_of_le_ne_top S.finite
    exact ((weight_submeasure _).countable_union (weight_lsc _) U).trans (tsum_le_tsum hu)
  · intro n hn k hk
    rcases lt_or_ge (f k) (S.cut n) with h|h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨n,⟨k,hk,rfl⟩,hn,h⟩)

variable {A B : Set ℕ}

/-- A Katětov reduction cannot send a late block marked only by A into
the union of a short initial segment and the fixed small set. -/
theorem almostSubset_of_katetov
    (h : Katetov (summableIdeal (S.code A)) (summableIdeal (S.code B))) :
    AlmostSubset A B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,hs,hcover⟩ := S.small_image_cover A f
  obtain ⟨N,hN⟩ := summable_pullback_bound (S.code_tall A) hf hs
  apply almostSubset_iff_eventually.mpr
  refine ⟨N,fun i hi ha => ?_⟩
  by_contra hb
  let n := 2*i+1
  have hma : n ∈ marked A := odd_marked.mpr ha
  have hmb : n ∉ marked B := fun e => hb (odd_marked.mp e)
  have hn : N ≤ S.cut n := (show N ≤ n by unfold n; omega).trans (S.increasing.id_le n)
  have sub : (S.block n : Set ℕ) ⊆ (f ⁻¹' (Iio (S.cut n) ∪ s)) \ Iio N := by
    intro k hk
    have hl : S.cut n ≤ k := (Finset.mem_Ico.mp hk).1
    exact ⟨hcover n hma k hk,not_lt.mpr (hn.trans hl)⟩
  exact (S.large_block B hmb).not_ge
    (((weight_submeasure _).mono sub).trans (hN (S.cut n)))

end SummableScale

theorem KatetovBlass.of_le {J K : SetIdeal ℕ} (h : PcfProject.Ideal.Le J K) :
    KatetovBlass J K := ⟨id,fun _ hs => hs,fun _ hs => h _ hs⟩

namespace SummableScale

variable (S : SummableScale) {A B : Set ℕ}

theorem katetov_iff :
    Katetov (summableIdeal (S.code A)) (summableIdeal (S.code B)) ↔ AlmostSubset A B :=
  ⟨S.almostSubset_of_katetov, fun h => (KatetovBlass.of_le (S.code_le h)).katetov⟩

theorem katetovBlass_iff :
    KatetovBlass (summableIdeal (S.code A)) (summableIdeal (S.code B)) ↔ AlmostSubset A B :=
  ⟨fun h => S.almostSubset_of_katetov h.katetov, fun h => KatetovBlass.of_le (S.code_le h)⟩

theorem le_iff :
    PcfProject.Ideal.Le (summableIdeal (S.code A)) (summableIdeal (S.code B)) ↔
      AlmostSubset A B :=
  ⟨fun h => S.katetovBlass_iff.mp (KatetovBlass.of_le h), S.code_le⟩

end SummableScale

/-- A single family of positive decreasing-to-zero weights realizes all
three comparisons, for arbitrary sets including the empty and full sets. -/
theorem summable_spectrum :
    ∃ w : Set ℕ → ℕ → ℝ≥0,
      (∀ A, (∀ k, 0 < w A k) ∧ Antitone (w A) ∧ Tendsto (w A) atTop (𝓝 0) ∧
        (summableIdeal (w A)).IsProper ∧ Tall (summableIdeal (w A))) ∧
      ∀ A B,
        (AlmostSubset A B ↔ PcfProject.Ideal.Le (summableIdeal (w A)) (summableIdeal (w B))) ∧
        (AlmostSubset A B ↔ KatetovBlass (summableIdeal (w A)) (summableIdeal (w B))) ∧
        (AlmostSubset A B ↔ Katetov (summableIdeal (w A)) (summableIdeal (w B))) := by
  obtain ⟨S⟩ := SummableScale.nonempty
  exact ⟨S.code,fun A => ⟨S.code_positive A,S.code_antitone A,S.code_tendsto A,
    S.code_proper A,S.code_tall A⟩,fun _ _ =>
      ⟨S.le_iff.symm,S.katetovBlass_iff.symm,S.katetov_iff.symm⟩⟩

end InfinitaryCombinatorics.SetIdeal
