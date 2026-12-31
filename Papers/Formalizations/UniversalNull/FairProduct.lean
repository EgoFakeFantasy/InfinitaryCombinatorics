import Formalizations.UniversalNull.CutMark
import Formalizations.UniversalNull.HullComplement

/-! Fix the fair coin and the countable positive law. The product
on Cantor space is invariant under every coordinatewise xor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance fairCoin_probability : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin,ENNReal.inv_two_add_inv_two]⟩

theorem fairCoin_singleton (i : Bool) : fairCoin {i} = 2⁻¹ := by
  cases i <;> simp [fairCoin,Measure.dirac_apply]

def keyLaw : Measure ℕ := Measure.sum (fun n => budget n • Measure.dirac n)

instance keyLaw_probability : IsProbabilityMeasure keyLaw :=
  ⟨by simp [keyLaw,Measure.sum_apply,budget_sum]⟩

theorem keyLaw_pos (n : ℕ) : 0 < keyLaw {n} := by
  rw [keyLaw,Measure.sum_apply _ (measurableSet_singleton _)]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum n)
  simpa using budget_pos n

def fairLaw : CutLaw where
  b := fairCoin
  a := keyLaw
  hb i := by rw [fairCoin_singleton,ENNReal.inv_pos]; norm_num
  ha := keyLaw_pos

abbrev cantorHaar := bits fairCoin

theorem fairCoin_xor (i : Bool) :
    fairCoin.map (fun j => i ^^ j) = fairCoin := by
  have m : Measurable (fun j => i ^^ j) := measurable_of_countable _
  ext S t
  rw [Measure.map_apply m t]
  cases i
  · simp
  classical
  simp [fairCoin,Measure.dirac_apply,Set.indicator_apply,add_comm]

theorem cantorHaar_invariant (x : Bits) :
    MeasurePreserving (fun y : Bits => fun i => x i ^^ y i) cantorHaar cantorHaar := by
  have m (i : ℕ) : Measurable (fun j => x i ^^ j) := measurable_of_countable _
  refine ⟨Measurable.of_eval (fun i => (m i).comp (measurable_pi_apply i)),?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => fairCoin) m).trans
    (congrArg Measure.infinitePi (funext fun i => fairCoin_xor (x i)))

theorem cantorHaar_prefix (n : ℕ) (s : Fin n → Bool) :
    cantorHaar (restrictBits n ⁻¹' {s}) = (2⁻¹ : ℝ≥0∞) ^ n := by
  have h : Measurable (restrictBits n) := Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [← Measure.map_apply h (measurableSet_singleton _)]
  change (bits fairCoin).map (fun w (i : Fin n) => w i.val) {s} = _
  rw [bits_map fairCoin (f := fun i : Fin n => i.val) Fin.val_injective,
    Measure.infinitePi_singleton_of_fintype]
  simp [fairCoin_singleton]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
