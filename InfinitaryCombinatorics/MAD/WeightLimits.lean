import InfinitaryCombinatorics.MAD.WeightMaps
import InfinitaryCombinatorics.MAD.WeightedIntervals

/-!
# Diverging weights and the finite-to-one requirement

If the weights on the domain of the reduction tend to infinity,
each fixed finite prefix on the other side can be replaced by one
late block. If the weights diverge on the range side, small domain
weights and large ratios obstruct even a Katětov reduction.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter
variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ}

theorem large_block (hc : ∀ n, (C n).Finite)
    (pos : ∀ n, 0 < h n) (ok : (weightedWidth C h).IsProper) (r a : ℕ) :
    ∃ n ≥ a, r * h n < (C n).ncard := by
  simpa only [univ_inter] using (positive_iff_often hc pos univ).mp ok r a

/-- Once an allowance is sufficiently large, every ratio it admits
can be realized after a given cutoff a. -/
theorem fits_late (hc : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) (a : ℕ) :
    ∃ b : ℕ, ∀ t m, b ≤ t → Fits C h 0 t m → Fits C h a t m := by
  obtain ⟨b,cap⟩ := ((finite_Iio a).image (fun i => (C i).ncard)).bddAbove
  obtain ⟨n,late,wide⟩ := large_block hc pos ok b a
  refine ⟨h n,fun t m big fits r hr lt => ?_⟩
  obtain ⟨i,_,small,hi⟩ := fits r hr lt
  rcases le_or_gt a i with ge | early
  · exact ⟨i,ge,small,hi⟩
  have le : (C i).ncard ≤ b := cap (mem_image_of_mem _ (show i ∈ Iio a from early))
  have rb := (Nat.le_mul_of_pos_right r (pos i)).trans (hi.le.trans le)
  exact ⟨n,late,big,
    (Nat.mul_le_mul_right _ rb).trans_lt wide⟩

theorem katetovBlass_of_tendsto (hc : ∀ n, (C n).Finite) (hd : ∀ j, (D j).Finite)
    (sepC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (pos : ∀ n, 0 < h n) (pos' : ∀ j, 0 < g j) (ok : (weightedWidth C h).IsProper)
    (lim : Tendsto g atTop atTop) (map : Katetov (weightedWidth C h) (weightedWidth D g)) :
    KatetovBlass (weightedWidth C h) (weightedWidth D g) := by
  obtain ⟨k,hk,test⟩ := (katetov_iff hc hd sepC sepD pos pos').mp map
  refine (katetovBlass_iff hc hd sepC sepD pos pos').mpr ⟨k,hk,fun a => ?_⟩
  obtain ⟨b,cap⟩ := fits_late hc pos ok a
  filter_upwards [lim.eventually (eventually_ge_atTop b)] with j big
  exact cap _ _ (big.trans (Nat.le_mul_of_pos_left _ hk)) (test j)

/-- After a single enlargement of the allowance, each band of bounded
weight has only finitely many blocks that still need to be mapped. -/
def ThinBands (D : ℕ → Set ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ b, ∀ᶠ j in atTop, g j ≤ b → (D j).ncard ≤ k * g j

theorem katetovBlass_iff_thinBands (hc : ∀ n, (C n).Finite) (hd : ∀ j, (D j).Finite)
    (sepC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (pos : ∀ n, 0 < h n) (pos' : ∀ j, 0 < g j) (ok : (weightedWidth C h).IsProper)
    (lim : Tendsto h atTop atTop) :
    KatetovBlass (weightedWidth C h) (weightedWidth D g) ↔
      Katetov (weightedWidth C h) (weightedWidth D g) ∧ ThinBands D g := by
  constructor
  · rintro ⟨f,fin,map⟩
    obtain ⟨k,_,fits⟩ := (katetovBlass_iff hc hd sepC sepD pos pos').mp ⟨f,fin,map⟩
    refine ⟨⟨f,map⟩,k,fun b => ?_⟩
    obtain ⟨a,high⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop (k*b)))
    filter_upwards [fits a] with j cap low
    by_contra! big
    obtain ⟨n,late,le,_⟩ := cap 1 zero_lt_one (by rwa [one_mul])
    exact (high n late).not_ge (le.trans (Nat.mul_le_mul_left _ low))
  rintro ⟨map,k,thin⟩
  obtain ⟨l,hl,test⟩ := (katetov_iff hc hd sepC sepD pos pos').mp map
  have large := hl.trans_le (le_max_right k l)
  refine (katetovBlass_iff hc hd sepC sepD pos pos').mpr ⟨max k l,large,fun a => ?_⟩
  obtain ⟨b,cap⟩ := fits_late hc pos ok a
  filter_upwards [thin b] with j law
  rcases le_total b (g j) with big | small
  · exact cap _ _ (big.trans (Nat.le_mul_of_pos_left _ large))
      ((test j).mono le_rfl (Nat.mul_le_mul_right _ (le_max_right _ _)))
  intro r hr lt
  have le := (law small).trans (Nat.mul_le_mul_right _ (le_max_left k l))
  exact (lt.not_ge (le.trans (Nat.le_mul_of_pos_left _ hr))).elim

end InfinitaryCombinatorics.SetIdeal.weightedWidth
