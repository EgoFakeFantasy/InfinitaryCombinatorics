import Formalizations.UniversalNull.TreeTest

/-! A positive compact set for the transported probability meets the
fresh random sample below every positive part of the old condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

variable (P : CantorCode M) (K : CompactTree M)
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

def CantorCode.positive (q : M) : Prop :=
  ∀ᶠ x in residual (Point M), x q → 0 < ((bits b).map (P.val x)) (branches K x)

theorem CantorCode.tree_mass (x : Point M) :
    inputs b a Unit (fibre (treeSet P K) x) =
      a {0} * ((bits b).map (P.val x)) (branches K x) := by
  obtain ⟨m,_⟩ := P.tree_read K b a
  have h : MeasurableSet (fibre (treeSet P K) x) :=
    (measurable_const.prodMk measurable_id) m
  have e : singleEquiv ⁻¹' fibre (treeSet P K) x =
      ({0} : Set ℕ) ×ˢ (P.val x ⁻¹' branches K x) := by
    ext y; rfl
  rw [← (single_law b a).map_eq,Measure.map_apply singleEquiv.measurable h,e,
    law,Measure.prod_prod,Measure.map_apply (P.val x).continuous.measurable
      (branches_compact K x).isClosed.measurableSet]

theorem CantorCode.tree_support (ha : 0 < a {0}) (q : M) :
    q ≤ project (extend (inputs b a Unit) M) (P.testTree K b a) ↔ P.positive K b q := by
  rw [← trace_residual_le]
  have r := (P.tree_read K b a).projection
  constructor
  · intro h
    filter_upwards [r,h] with x hx hv hq
    have k := hx.mp (hv hq)
    rw [P.tree_mass] at k
    exact pos_of_mul_pos_right k bot_le
  intro h
  filter_upwards [r,h] with x hx hv hq
  apply hx.mpr
  rw [P.tree_mass]
  exact pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (hv hq).ne')

theorem CantorCode.tree_positive (ha : 0 < a {0}) (q : M) (n : q ≠ ⊥)
    (h : P.positive K b q) :
    extend (inputs b a Unit) M q ⊓ P.testTree K b a ≠ ⊥ := by
  rw [ne_eq,← project_inf_eq_bot,inf_eq_left.mpr ((P.tree_support K b a ha q).mpr h)]
  exact n

theorem CantorCode.positive_up (q : M) (h : P.positive K b q) (e : CompleteLatticeHom M N) :
    (P.up e).positive (pushTree e K) b (e q) :=
  (residual_pull e.toBoundedLatticeHom (project e) (Relative.proj_gc e)).eventually h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
