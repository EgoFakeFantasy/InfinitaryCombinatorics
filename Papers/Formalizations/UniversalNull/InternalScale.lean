import Formalizations.UniversalNull.InternalFractions
import Formalizations.UniversalNull.ScaleArithmetic

/-! The Archimedean property applies to arbitrary subsets in the
quotient. Iteration from zero uses a standard finite witness separately
for each pair of rational names. -/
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

theorem Viewer.scale_arch :
    ArchScale_d U.model (U.proj (rationalName B)) (U.proj (ltName B))
      (U.proj (sumName B)) (U.proj (ratName B 0)) := by
  unfold ArchScale_d
  revert U
  rat_view a
  rat_view b
  intro U h R zero step
  have p := (U.lt_iff _ _).mp h
  obtain ⟨n,k⟩ := exists_nat_gt (b / a)
  refine ⟨_,U.rat_in (n*a),?_,(U.lt_iff _ _).mpr ((div_lt_iff₀ p).mp k)⟩
  clear k
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    exact step _ (U.rat_in (n*a)) _ (U.rat_in ((n+1 : ℕ)*a)) ih
      ((U.sum_iff _ _ _).mpr (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]))

theorem precision_double (n : ℕ) : precision (n+1) + precision (n+1) = precision n := by
  simp only [precision,pow_succ _ (n+1)]
  ring

set_option maxHeartbeats 800000 in
theorem Viewer.scale_half :
    HalfScale_d U.model (U.proj omegaPacket) (U.proj (rationalName B))
      (U.proj (sumName B)) (U.proj (ratName B 1)) (U.proj (halfName B)) := by
  refine ⟨?_,?_,?_⟩
  · revert U
    index_view n
    intro U
    refine ⟨_,U.rat_in (precision n),?_⟩
    revert U
    rat_view r
    intro U
    rw [U.half_iff,U.rat_ext]
    exact eq_comm
  · revert U
    index_view n
    rat_view r
    intro U e k
    have a : n = 0 := Nat.eq_zero_of_not_pos (fun l => e _ (U.lt_check l))
    rw [U.half_iff,a] at k
    rw [U.sum_iff,← k]
    norm_num [precision]
  unfold NextIndex_d
  revert U
  index_view n
  index_view m
  rat_view r
  rat_view s
  intro U t h k
  have e := (U.next_iff n m).mp t
  rw [U.half_iff,e] at k
  rw [U.half_iff] at h
  rw [U.sum_iff,← h,← k]
  exact precision_double _

theorem Viewer.scale :
    Scale_d U.model (U.proj omegaPacket) (U.proj (rationalName B)) (U.proj (ltName B))
      (U.proj (sumName B)) (U.proj (ratName B 0)) (U.proj (ratName B 1))
      (U.proj (halfName B)) :=
  ⟨U.rat_in _,U.rat_in _,(U.lt_iff _ _).mpr zero_lt_one,U.scale_order,U.scale_sum,
    U.scale_assoc,U.scale_shift,U.scale_arch,U.scale_half,U.reciprocals,U.fractions⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
