import InfinitaryCombinatorics.MAD.WeightSummableSpectrum
import InfinitaryCombinatorics.MAD.Spectrum
import Mathlib.Order.Antichain

/-!
# A common strict interval for extensions of the weighted spectrum

The largest allowance can be multiplied by the row number plus one.
After the first row, each normalized cost is then bounded by the
preceding reciprocal scale. This leaves room to enlarge any of the
coded ideals while retaining the original two summable endpoints.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set Cardinal
open scoped ENNReal

noncomputable def ceilingWidth : SetIdeal ℕ :=
  weightedWidth rows (fun n => (n+1) * allowance univ n)

theorem ceiling_sum :
    (∑' n, (((n+1) * allowance univ n : ℕ) : ℝ≥0∞) / (rows n).ncard) ≠ ∞ := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (Nat.cast_ne_zero.mpr (length_pos 0).ne'),?_⟩
  have bound (n : ℕ) :
      (((n+1+1) * allowance univ (n+1) : ℕ) : ℝ≥0∞) / (rows (n+1)).ncard ≤
        (2⁻¹ : ℝ≥0∞)^n := by
    have card : (rows (n+1)).ncard = scale n * ((n+2) * scale (n+2)) := by
      rw [len,scale,mul_assoc,mul_left_comm]
    apply le_trans (b := (scale n : ℝ≥0∞)⁻¹)
    · rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (length_pos (n+1)).ne')
        (ENNReal.natCast_ne_top _),card,Nat.cast_mul (scale n),
        ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr (scale_pos n).ne')
          (ENNReal.natCast_ne_top _)]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left (n+2) (upper univ (n+1)))
    rw [← ENNReal.inv_pow,ENNReal.inv_le_inv]
    exact_mod_cast pow_le_scale n
  have cap := tsum_le_tsum bound
  rw [ENNReal.tsum_geometric_two] at cap
  exact ne_top_of_le_ne_top (by simp) cap

theorem ceiling_le_summable : PcfProject.Ideal.Le ceilingWidth (summableIdeal upperRate) :=
  le_summable fin dis cover (h := fun n => (n+1) * allowance univ n) length_pos ceiling_sum

theorem ceiling_proper : ceilingWidth.IsProper :=
  fun sm => lengthRate_proper fin dis length_pos (ceiling_le_summable _ sm)

theorem le_ceiling : PcfProject.Ideal.Le (ideal univ) ceilingWidth := by
  intro p hp
  obtain ⟨r,cap⟩ := (small_iff (h := allowance univ) fin {i | p i}).mp hp
  refine (small_iff (h := fun n => (n+1) * allowance univ n) fin {i | p i}).mpr
    ⟨r,fun n => ?_⟩
  exact (cap n).trans (Nat.mul_le_mul_left r (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))

/-- Both strict comparisons persist throughout the inclusion interval,
even when the intermediate ideal has no specified presentation. -/
theorem envelope (K : SetIdeal ℕ) (lo : PcfProject.Ideal.Le (ideal ∅) K)
    (hi : PcfProject.Ideal.Le K ceilingWidth) :
    KatetovBlass (summableIdeal lowerRate) K ∧
    ¬ Katetov K (summableIdeal lowerRate) ∧
    KatetovBlass K (summableIdeal upperRate) ∧
    ¬ Katetov (summableIdeal upperRate) K := by
  have left : KatetovBlass (ideal ∅) K := ⟨id,fun _ hs => hs,fun _ hs => lo _ hs⟩
  have right : KatetovBlass K ceilingWidth := ⟨id,fun _ hs => hs,fun _ hs => hi _ hs⟩
  have top : KatetovBlass ceilingWidth (summableIdeal upperRate) :=
    ⟨id,fun _ hs => hs,fun _ hs => ceiling_le_summable _ hs⟩
  have strict : ¬ Katetov (summableIdeal upperRate) ceilingWidth :=
    not_katetov_lengthRate fin dis cover (h := fun n => (n+1) * allowance univ n)
      (fun n => mul_pos (Nat.succ_pos n) (pos univ n)) length_pos ceiling_sum
  obtain ⟨base,neg,_⟩ := strict_summable_interval ∅
  exact ⟨base.trans left,fun rev => neg (left.katetov.trans rev),
    right.trans top,fun rev => strict (rev.trans right.katetov)⟩

/-- Reflecting Katětov reductions to almost inclusion suffices for the
antichain. The forward reductions need not be specified. -/
theorem antichain_of_reflection (J : Set ℕ → SetIdeal ℕ)
    (reflect : ∀ s t, Katetov (J s) (J t) → AlmostSubset s t) :
    ∃ F ⊆ range J, #F = 𝔠 ∧ IsAntichain Katetov F := by
  obtain ⟨A,hA,card⟩ := MADTheory.spectrum_max.1
  have ha := hA.1.2
  let f (a : A) := J a.val
  have eq (a b : A) (h : Katetov (f a) (f b)) : a = b := by
    have sub := reflect a.val b.val h
    have hi : (a.val ∩ b.val).Infinite :=
      ((AlmostSubset.refl a.val).inter sub).infinite (ha.1 _ a.property)
    apply Subtype.ext
    by_contra ne
    exact hi (ha.2 _ a.property _ b.property ne)
  have inj : Function.Injective f := by
    intro a b h
    exact eq a b (by rw [h]; exact Katetov.refl _)
  refine ⟨range f,?_,(mk_range_eq f inj).trans card,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
  exact fun h => ne (congrArg f (eq a b h))

/-- One pair of tall summable ideals strictly bounds the entire antichain. -/
theorem antichain_in_envelope :
    ∃ F ⊆ range ideal, #F = 𝔠 ∧ IsAntichain Katetov F ∧
      ∀ K ∈ F, Admissible K ∧ Tall K ∧ FSigma K ∧
        KatetovBlass (summableIdeal lowerRate) K ∧
        ¬ Katetov K (summableIdeal lowerRate) ∧
        KatetovBlass K (summableIdeal upperRate) ∧
        ¬ Katetov (summableIdeal upperRate) K := by
  obtain ⟨F,sub,size,anti⟩ := antichain_of_reflection ideal fun _ _ => almostSubset_of_katetov
  refine ⟨F,sub,size,anti,fun K mem => ?_⟩
  obtain ⟨s,rfl⟩ := sub mem
  obtain ⟨ad,tall,fs⟩ := properties s
  have lo : PcfProject.Ideal.Le (ideal ∅) (ideal s) :=
    le_of_almostSubset (almostSubset_of_subset (empty_subset s))
  have hi : PcfProject.Ideal.Le (ideal s) (ideal univ) :=
    le_of_almostSubset (almostSubset_of_subset (subset_univ s))
  exact ⟨ad,tall,fs,envelope _ lo (fun _ hs => le_ceiling _ (hi _ hs))⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
