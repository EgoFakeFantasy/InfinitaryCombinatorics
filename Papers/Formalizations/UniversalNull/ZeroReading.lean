import Formalizations.UniversalNull.GroveName
import Formalizations.UniversalNull.SamplerActivation

/-! Restricting at key zero in the complete Boolean algebra rather
than merely at individual inputs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

def zeroKeys : Set (Unit → Input) := {y | (y ()).1 = 0}

theorem zeroKeys_meas : MeasurableSet zeroKeys :=
  ((measurable_pi_apply ()).fst) (measurableSet_singleton 0)

theorem zeroKeys_mass : inputs b a Unit zeroKeys = a {0} := by
  rw [← (single_law b a).map_eq,Measure.map_apply singleEquiv.measurable zeroKeys_meas]
  have e : singleEquiv ⁻¹' zeroKeys = ({0} : Set ℕ) ×ˢ (univ : Set Bits) := by
    ext y
    rw [mem_prod,and_iff_left (mem_univ _)]
    rfl
  rw [e,law,Measure.prod_prod,measure_univ,mul_one]

variable (F : Grove f → C(Bits, Bits)) (mF : Measurable F)

def evalAtZero (n : ℕ) : Set (Grove f × (Unit → Input)) :=
  {v | F v.1 (v.2 ()).2 n = true}

include mF in
theorem evalAtZero_meas (n : ℕ) : MeasurableSet (evalAtZero f F n) := by
  have a : Measurable (fun v : Grove f × (Unit → Input) => F v.1 (v.2 ()).2) :=
    (continuous_eval (F := C(Bits, Bits))).measurable.comp
      ((mF.comp measurable_fst).prodMk (((measurable_pi_apply ()).comp measurable_snd).snd))
  exact a.eval (measurableSet_singleton true)

def evaluated (n : ℕ) := catJoint (inputs b a Unit) (evalAtZero_meas f F mF n)

def zeroEvent (Y : Type u) [CompleteBooleanAlgebra Y] :=
  inputEvent (inputs b a Unit) Y zeroKeys

theorem zero_eq (n : ℕ) (v : Extension (inputs b a Unit) (GroveBA f))
    (h : groveZero f b a v F n) :
    zeroEvent b a _ ⊓ v = zeroEvent b a _ ⊓ evaluated f b a F mF n := by
  obtain ⟨S,m,e,hw⟩ := h
  have z : sections (inputs b a Unit) (Grove f) (zeroEvent b a _) =
      event _ _ (measurable_snd zeroKeys_meas) :=
    onSpace_test (catIso (Grove f)) _ zeroKeys_meas
  apply (sections (inputs b a Unit) (Grove f)).injective
  rw [InfHomClass.map_inf,InfHomClass.map_inf,z,e,evaluated,joint_val]
  change event _ _ ((measurable_snd zeroKeys_meas).inter m) =
    event _ _ ((measurable_snd zeroKeys_meas).inter (evalAtZero_meas f F mF n))
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply eventually_curry_iff.mpr
  filter_upwards [hw] with w t
  exact Eventually.of_forall fun y => propext (and_congr_right (t y))


theorem zero_support (Y : Type u) [CompleteBooleanAlgebra Y] (ha : 0 < a {0}) :
    project (extend (inputs b a Unit) Y) (zeroEvent b a Y) = ⊤ := by
  apply top_unique
  apply (trace_residual_le _ _).mp
  filter_upwards [(fullProbability (inputs b a Unit) Y).property.support (zeroEvent b a Y)]
    with x h _
  apply h.mp
  change 0 < (distribution (inputs b a Unit) Y).p x
    (present _ _ (zeroEvent b a Y))
  rw [zeroEvent,inputEvent,OrderIso.apply_symm_apply,Law.test_mass _ zeroKeys_meas,
    zeroKeys_mass]
  exact ha

theorem zero_meets (Y : Type u) [CompleteBooleanAlgebra Y] (ha : 0 < a {0}) (v : Y)
    (n : v ≠ ⊥) :
    extend (inputs b a Unit) Y v ⊓ zeroEvent b a Y ≠ ⊥ := by
  rw [ne_eq,← project_inf_eq_bot,zero_support b a Y ha,inf_top_eq]
  exact n

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
