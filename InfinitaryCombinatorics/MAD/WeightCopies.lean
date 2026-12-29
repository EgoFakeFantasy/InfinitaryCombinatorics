import InfinitaryCombinatorics.MAD.WeightLimits
import Mathlib.Data.Nat.Pairing

/-!
# Repeating the finite blocks separates two reduction orders

Copy each weighted row into infinitely many disjoint rows. The new
ideal has the same Katětov degree but is strictly smaller for
finite-to-one maps whenever the old weights tend to infinity.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter MADTheory
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

/-- Replicate the profile, indexing the repetitions by the second
coordinate of a pairing function. -/
noncomputable def copies (C : ℕ → Set ℕ) (j : ℕ) : Set ℕ :=
  rowBlocks (fun k => (C k.unpair.1).ncard) j

def copyWeight (h : ℕ → ℕ) (j : ℕ) := h j.unpair.1

theorem copy_finite (C : ℕ → Set ℕ) (j : ℕ) : (copies C j).Finite :=
  rowBlocks_finite _ _

theorem copy_disjoint (len : ∀ n, 0 < (C n).ncard) :
    Pairwise (fun i j => Disjoint (copies C i) (copies C j)) :=
  rowBlocks_disjoint (l := fun k => (C k.unpair.1).ncard) fun _ => len _

theorem copy_ideal (hc : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n)
    (len : ∀ n, 0 < (C n).ncard) (ok : (weightedWidth C h).IsProper) :
    Admissible (weightedWidth (copies C) (copyWeight h)) ∧
      Tall (weightedWidth (copies C) (copyWeight h)) ∧
      FSigma (weightedWidth (copies C) (copyWeight h)) := by
  have cp : ∀ j, 0 < copyWeight h j := fun _ => pos _
  refine ⟨admissible cp ?_,tall (copy_finite _) (locallyFinite_of_disjoint (copy_disjoint len)) cp,
    fsigma _ _⟩
  apply (positive_iff (copy_finite _) univ).mpr
  intro r
  obtain ⟨n,_,big⟩ := large_block hc pos ok r 0
  exact ⟨Nat.pair n 0,by simpa only [univ_inter,copies,rowBlocks_ncard,copyWeight,Nat.unpair_pair] using big⟩

theorem copies_not_thin (hc : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) : ¬ ThinBands (copies C) (copyWeight h) := by
  rintro ⟨k,thin⟩
  obtain ⟨n,_,big⟩ := large_block hc pos ok k 0
  obtain ⟨m,cap⟩ := eventually_atTop.1 (thin (h n))
  have le := cap (Nat.pair n m) (Nat.right_le_pair _ _)
  simp only [copies,rowBlocks_ncard,copyWeight,Nat.unpair_pair] at le
  exact big.not_ge (le le_rfl)

theorem copy_separation (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < (C n).ncard)
    (ok : (weightedWidth C h).IsProper) (lim : Tendsto h atTop atTop) :
    Katetov (weightedWidth C h) (weightedWidth (copies C) (copyWeight h)) ∧
      KatetovBlass (weightedWidth (copies C) (copyWeight h)) (weightedWidth C h) ∧
      ¬ KatetovBlass (weightedWidth C h) (weightedWidth (copies C) (copyWeight h)) := by
  have cp : ∀ j, 0 < copyWeight h j := fun _ => pos _
  have sep := copy_disjoint len
  refine ⟨(katetov_iff hc (copy_finite _) dis sep pos cp).mpr ?_,
    (katetovBlass_iff (copy_finite _) hc sep dis cp pos).mpr ?_,?_⟩
  · refine ⟨1,zero_lt_one,fun j r _ lt => ⟨j.unpair.1,Nat.zero_le _,?_,?_⟩⟩
    · rw [one_mul]; exact le_rfl
    simpa only [copies,rowBlocks_ncard,copyWeight,one_mul] using lt
  · refine ⟨1,zero_lt_one,fun a => Eventually.of_forall fun j r _ lt =>
      ⟨Nat.pair j a,Nat.right_le_pair _ _,?_,?_⟩⟩
    · simp [copyWeight]
    simpa only [copies,rowBlocks_ncard,copyWeight,one_mul,Nat.unpair_pair] using lt
  intro kb
  exact copies_not_thin hc pos ok
    ((katetovBlass_iff_thinBands hc (copy_finite _) dis sep pos cp ok lim).mp kb).2

end InfinitaryCombinatorics.SetIdeal.weightedWidth
