import Formalizations.UniversalNull.ScaleArithmetic

/-! The scale has all integer-denominator fractions and no extra
elements. Each external instance first gives a Boolean truth,
so the quotient result includes nonstandard parameters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable (U : Viewer B)

theorem Viewer.repeated (n : ℕ) (q : ℚ) :
    Repeated_d U.model (U.proj omegaPacket) (U.proj (rationalName B))
      (U.proj (sumName B)) (U.proj (ratName B 0)) (U.proj (checkNat n))
      (U.proj (ratName B q)) (U.proj (ratName B (n*q))) := by
  intro R z t
  induction n with
  | zero =>
    simpa using z _ (U.check_mem 0) U.empty_check
  | succ n ih =>
    exact t _ (U.check_mem n) _ (U.check_mem (n+1)) _ (U.rat_in (n*q))
      _ (U.rat_in ((n+1 : ℕ)*q)) ((U.next_iff n _).mpr rfl) ih
      ((U.sum_iff _ _ _).mpr (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]))

set_option maxHeartbeats 1000000 in
theorem Viewer.reciprocals :
    Reciprocals_d U.model (U.proj omegaPacket) (U.proj (rationalName B))
      (U.proj (sumName B)) (U.proj (ratName B 0)) (U.proj (ratName B 1)) := by
  unfold Reciprocals_d Repeated_d NextIndex_d
  revert U
  index_view n
  intro U a
  have h : n ≠ 0 := by
    rintro rfl
    exact U.empty_check _ a.choose_spec
  refine ⟨_,U.rat_in (n : ℚ)⁻¹,?_⟩
  have e := U.repeated n (n : ℚ)⁻¹
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h)] at e
  exact e

theorem integral_balance (k : ℤ) :
    (k : ℚ) + ((-k).toNat : ℚ) = k.toNat := by
  exact_mod_cast (show k + ((-k).toNat : ℤ) = k.toNat by omega)

set_option maxHeartbeats 2500000 in
theorem Viewer.fractions :
    Fractions_d U.model (U.proj omegaPacket) (U.proj (rationalName B))
      (U.proj (sumName B)) (U.proj (ratName B 0)) (U.proj (ratName B 1)) := by
  unfold Fractions_d Repeated_d NextIndex_d
  revert U
  rat_view q
  intro U
  refine ⟨_,U.check_mem q.den,⟨_,U.lt_check q.den_pos⟩,
    _,U.check_mem (-q.num).toNat,_,U.check_mem q.num.toNat,
    _,U.rat_in (q.den*q),_,U.rat_in ((-q.num).toNat*1 : ℚ),
    _,U.rat_in (q.num.toNat*1 : ℚ),U.repeated _ _,U.repeated _ _,U.repeated _ _,?_⟩
  apply (U.sum_iff _ _ _).mpr
  rw [Rat.den_mul_eq_num,mul_one,mul_one]
  exact integral_balance q.num

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
