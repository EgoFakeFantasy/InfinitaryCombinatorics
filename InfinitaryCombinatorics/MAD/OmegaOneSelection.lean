import InfinitaryCombinatorics.MAD.PositiveProtocols
import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.Completion
import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Invariants.SplittingBounds

/-!
# The ω₁ selection principle and cardinal consequences

The principle is a hypothesis about choices in the current universe.
The bound ω₁ < 𝔭 gives a sufficient condition. All the consequences
below use the principle itself and do not require that bound.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants History

/-- Uniform selection for every admissible Fσ ideal and compatible
family of at most ℵ₁ positive, pairwise almost disjoint generators. -/
def OmegaOneOrthogonalSelection : Prop :=
  ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)), Admissible J → FSigma J → ADMod J A →
    (generatedMod J A).IsProper → #A ≤ ℵ₁ → OrthogonalSelection J A OmegaOne

theorem omegaOneOrthogonalSelection_of_lt_p (big : ℵ₁ < pseudoIntersectionNumber) :
    OmegaOneOrthogonalSelection := by
  intro J A hj hf ha proper size
  exact ha.orthogonalSelection_of_lt_p hj hf proper
    ((mk_ord_toType _).trans_lt big) (size.trans_lt big)

namespace OmegaOneOrthogonalSelection

private theorem fin_admissible : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
  ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩

variable (sel : OmegaOneOrthogonalSelection)
include sel

theorem maximalMod_size {J : SetIdeal ℕ} {A : Set (Set ℕ)} (hj : Admissible J)
    (hf : FSigma J) (hi : A.Infinite) (hm : MaximalMod J A) : ℵ₁ < #A := by
  exact lt_of_not_ge fun small =>
    (sel J A hj hf hm.1 (hm.1.generatedMod_proper hi) small).not_maximalMod hj hm

theorem aleph_one_lt_a : ℵ₁ < almostDisjointnessNumber := by
  obtain ⟨M,mad,eq⟩ := exists_minimum_mad_nat
  obtain ⟨inf,hm⟩ := (mad_iff_maximalMod M).mp mad
  exact (sel.maximalMod_size fin_admissible finiteSet_presentation.fsigma inf hm).trans_eq eq

theorem aleph_one_lt_sigmaK : ℵ₁ < sigmaK := by
  let J := PcfProject.Ideal.finiteSet ℕ
  have hj : Admissible J := fin_admissible
  have ha : ADMod J ∅ := ⟨fun _ m => False.elim m,fun _ m => False.elim m⟩
  have eq : generatedMod J ∅ = J := generatedMod_eq_of_smallFamily (fun _ m => False.elim m)
  have run := sel J ∅ hj finiteSet_presentation.fsigma ha (by rw [eq]; exact hj.1)
    (by simp)
  exact run.aleph_one_lt_sigmaK ha hj

/-- If the continuum is ℵ₂, every infinite maximal family for any
admissible Fσ ideal has size continuum, as do the two product bounds
σK and 𝔰 and the ordinary almost disjointness number. -/
theorem continuum_equalities (c : 𝔠 = Order.succ (ℵ₁ : Cardinal.{0})) :
    sigmaK = 𝔠 ∧ R0.splittingNumber = 𝔠 ∧ almostDisjointnessNumber = 𝔠 ∧
      ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)), Admissible J → FSigma J →
        A.Infinite → MaximalMod J A → #A = 𝔠 := by
  have low : 𝔠 ≤ sigmaK := c.trans_le (Order.succ_le_iff.mpr sel.aleph_one_lt_sigmaK)
  have high : R0.splittingNumber ≤ 𝔠 := splittingNumber_le_continuum.trans_eq two_power_aleph0
  refine ⟨le_antisymm (sigma_bounds.2.2.trans high) low,
    le_antisymm high (low.trans sigma_bounds.2.2),
    le_antisymm almostDisjointness_bounds.2.2
      (c.trans_le (Order.succ_le_iff.mpr sel.aleph_one_lt_a)),?_⟩
  intro J A hj hf hi hm
  exact le_antisymm ((mk_set_le A).trans_eq mk_set_nat)
    (c.trans_le (Order.succ_le_iff.mpr (sel.maximalMod_size hj hf hi hm)))

end OmegaOneOrthogonalSelection

end InfinitaryCombinatorics.MADTheory
