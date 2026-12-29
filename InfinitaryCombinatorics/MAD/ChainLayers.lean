import InfinitaryCombinatorics.MAD.ChainDetection
import InfinitaryCombinatorics.MAD.FirstPositiveLayer
import InfinitaryCombinatorics.Invariants.BoundingScale

/-!
# One family of functions for all positive choices along descending chains

The same functions work simultaneously for every base ideal, family,
domain, finite-to-one map and chain. Passing to the first positive cut
uses the countability of the earlier positions.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal Cardinal Invariants

theorem SetIdeal.chainCut_almost_mono (D : ℕ → Set ℕ) {f g : ℕ → ℕ}
    (h : {n | g n ≤ f n}.Finite) : AlmostSubset (chainCut D f) (chainCut D g) := by
  apply (h.biUnion fun n _ => finite_Iio (f n)).subset
  rintro x ⟨hx,out⟩
  obtain ⟨n,mem,lt⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨n,le_of_not_gt (fun gt =>
    out (mem_iUnion.mpr ⟨n,mem,(show x < f n from lt).trans gt⟩)),lt⟩

theorem Invariants.countable_before_bounding (hb : boundingNumber = ℵ₁)
    (i : boundingNumber.ord.ToType) : (Iio i).Countable := by
  have lt : #(Iio i) < boundingNumber := lt_ord.mp (Ordinal.typein_lt_self i)
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (lt.trans_eq hb))

namespace MADTheory

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {D : ℕ → Set ℕ} {p : ℕ → ℕ}

theorem ADMod.detect_chain_layer {X : Type} [LinearOrder X] [WellFoundedLT X]
    (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J) (hp : FiniteToOne p)
    (dec : Antitone D) (f : X → ℕ → ℕ)
    (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite)
    (count : ∀ i : X, (Iio i).Countable) (Y : Set ℕ) :
    (∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ (chainPIdeal D).Small (· ∈ p '' Z)) ↔
      ∃ i, ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧
        FollowsLayer (fun j => chainCut D (f j)) i (p '' Z) := by
  constructor
  · intro hit
    have properOfHit := hit
    obtain ⟨_,_,pos,_⟩ := properOfHit
    have proper : (generatedMod J A).IsProper :=
      fun h => pos ((generatedMod J A).subset_small h fun _ _ => trivial)
    exact (first_positive_layer count (generatedMod_admissible hj proper)
      (ha.generatedMod_pPlus hj fs.positivePseudointersections) hp).mp
      ((ha.detect_chain hj fs hp dec f unb Y).mp hit)
  rintro ⟨i,Z,sub,pos,follow⟩
  refine ⟨Z,sub,pos,(chainPIdeal_small _ _).mpr fun n => ?_⟩
  exact follow.1.trans ((chainPIdeal_small _ _).mp (chainCut_small dec (f i)) n)

end MADTheory
end InfinitaryCombinatorics
