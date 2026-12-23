import Formalizations.UniversalNull.RationalNames

/-! Order and group axioms in the quotient. Reducing a universal
quantifier to the rational names always uses the Boolean reading of
its body before testing individual rationals. -/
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

theorem Viewer.scale_order :
    ScaleOrder_d U.model (U.proj (rationalName B)) (U.proj (ltName B)) := by
  refine ⟨?_,?_,?_⟩
  · revert U
    rat_view a
    intro U
    rw [U.lt_iff]
    exact lt_irrefl _
  · revert U
    rat_view a
    rat_view b
    intro U
    rw [U.lt_iff,U.lt_iff,U.rat_ext]
    exact lt_trichotomy _ _
  revert U
  rat_view a
  rat_view b
  rat_view c
  intro U
  simp only [U.lt_iff]
  exact lt_trans

theorem Viewer.scale_sum :
    ScaleSum_d U.model (U.proj (rationalName B)) (U.proj (sumName B))
      (U.proj (ratName B 0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · revert U
    rat_view a
    rat_view b
    intro U
    refine ⟨_,U.rat_in (a+b),?_⟩
    revert U
    rat_view c
    intro U
    rw [U.sum_iff,U.rat_ext]
    exact eq_comm
  · revert U
    rat_view a
    intro U
    exact (U.sum_iff _ _ _).mpr (add_zero _)
  · revert U
    rat_view a
    intro U
    exact ⟨_,U.rat_in (-a),(U.sum_iff _ _ _).mpr (add_neg_cancel _)⟩
  revert U
  rat_view a
  rat_view b
  rat_view c
  intro U
  rw [U.sum_iff,U.sum_iff,add_comm]
  exact id

set_option maxHeartbeats 800000 in
theorem Viewer.scale_assoc :
    ScaleAssoc_d U.model (U.proj (rationalName B)) (U.proj (sumName B)) := by
  unfold ScaleAssoc_d
  revert U
  rat_view a
  rat_view b
  rat_view c
  rat_view x
  rat_view y
  rat_view t
  intro U
  simp only [U.sum_iff]
  rintro rfl rfl rfl
  exact (add_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
theorem Viewer.scale_shift :
    ScaleShift_d U.model (U.proj (rationalName B)) (U.proj (ltName B))
      (U.proj (sumName B)) := by
  unfold ScaleShift_d
  revert U
  rat_view a
  rat_view b
  rat_view c
  rat_view x
  rat_view y
  intro U
  simp only [U.sum_iff,U.lt_iff]
  rintro rfl rfl h
  exact add_lt_add_left h _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
