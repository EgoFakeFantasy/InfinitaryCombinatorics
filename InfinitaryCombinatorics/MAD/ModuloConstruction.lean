import InfinitaryCombinatorics.MAD.ModuloBlocks
import InfinitaryCombinatorics.MAD.ModuloMultiplicity
import InfinitaryCombinatorics.MAD.ModuloRefinement

/-!
# Two constructions of completely separable families modulo an ideal

A P-ideal allows the diagonal argument up to 𝔟. Under CH all proper
initial segments of the schedule are countable, so the P⁺ condition
alone suffices. The output contains the prescribed seed literally.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {J : SetIdeal ℕ} {B : Set (Set ℕ)}

theorem ADMod.extension_of_b_eq_continuum (hb : ADMod J B) (hi : B.Infinite)
    (hc : #B < 𝔠) (hj : Admissible J) (hp : PIdeal J) (hplus : PositivePseudointersections J)
    (b : boundingNumber = 𝔠) :
    ∃ A, B ⊆ A ∧ CompletelySeparableMod J A ∧ #A = 𝔠 := by
  obtain ⟨A,sub,cs⟩ := hb.completelySeparableMod_extension hi hc
    (fun _ ha h _ => ha.refine_positive hj hp hplus (h.trans_eq b.symm))
  exact ⟨A,sub,cs,cs.card hj⟩

theorem ADMod.extension_of_ch (hb : ADMod J B) (hi : B.Infinite)
    (hc : B.Countable) (hj : Admissible J) (hplus : PositivePseudointersections J)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, B ⊆ A ∧ CompletelySeparableMod J A ∧ #A = 𝔠 := by
  have size := (le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum
  have count {A : Set (Set ℕ)} (h : #A < 𝔠) : A.Countable := by
    apply le_aleph0_iff_set_countable.mp
    exact le_of_not_gt fun g => (h.trans_eq ch).not_ge (aleph_one_le_iff.mpr g)
  obtain ⟨A,sub,cs⟩ := hb.completelySeparableMod_extension hi size
    (fun _ _ h _ => refine_positive_of_countable hj hplus (count h))
  exact ⟨A,sub,cs,cs.card hj⟩

theorem completelySeparableMod_of_b_eq_continuum (hf : FSigma J) (hj : Admissible J)
    (hp : PIdeal J) (b : boundingNumber = 𝔠) :
    ∃ A, CompletelySeparableMod J A ∧ #A = 𝔠 := by
  obtain ⟨B,hc,hi,hb⟩ := exists_countable_infinite_adMod_of_fsigma hf hj
  obtain ⟨A,_,cs⟩ := hb.extension_of_b_eq_continuum hi
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
    hj hp hf.positivePseudointersections b
  exact ⟨A,cs⟩

theorem completelySeparableMod_of_ch (hf : FSigma J) (hj : Admissible J) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, CompletelySeparableMod J A ∧ #A = 𝔠 := by
  obtain ⟨B,hc,hi,hb⟩ := exists_countable_infinite_adMod_of_fsigma hf hj
  obtain ⟨A,_,cs⟩ := hb.extension_of_ch hi hc hj hf.positivePseudointersections ch
  exact ⟨A,cs⟩

end InfinitaryCombinatorics.MADTheory
