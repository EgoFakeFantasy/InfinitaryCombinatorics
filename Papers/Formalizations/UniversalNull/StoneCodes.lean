import Formalizations.UniversalNull.CantorMapNames
import Formalizations.UniversalNull.ZeroReading

/-! A single code and its transport through complete embeddings.
Both the map and every bit of its random evaluation are transported. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

structure CantorCode (M : Type u) [CompleteBooleanAlgebra M] where
  val : Point M → C(Bits,Bits)
  meas : Measurable val
  inj : ∀ᶠ x in residual (Point M), Function.Injective (val x)

variable (P : CantorCode M)

def CantorCode.up (i : CompleteLatticeHom M N) : CantorCode N where
  val x := P.val (stonePull i.toBoundedLatticeHom x)
  meas := P.meas.comp (continuous_pull _).measurable
  inj := (residual_pull _ (project i) (Relative.proj_gc i)).eventually P.inj

def applyCode {X : Type u} (F : X → C(Bits,Bits)) (v : X × (Unit → Input)) :=
  F v.1 (v.2 ()).2

theorem applyCode_meas {X : Type u} [MeasurableSpace X] {F : X → C(Bits,Bits)}
    (h : Measurable F) : Measurable (applyCode F) :=
  (continuous_eval (F := C(Bits, Bits))).measurable.comp
    ((h.comp measurable_fst).prodMk (((measurable_pi_apply ()).comp measurable_snd).snd))

theorem code_test {X : Type u} [MeasurableSpace X] {F : X → C(Bits,Bits)}
    (h : Measurable F) (n : ℕ) : MeasurableSet {v | applyCode F v n = true} :=
  (applyCode_meas h).eval (measurableSet_singleton true)


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

def CantorCode.run (n : ℕ) : Extension (inputs b a Unit) M := joint (code_test P.meas n)

theorem CantorCode.run_up (i : CompleteLatticeHom M N) (n : ℕ) :
    rebase (inputs b a Unit) i (P.run b a n) = (P.up i).run b a n := rfl

include hb ha in
theorem CantorCode.atomless :
    ∀ᶠ x in residual (Point M), NoAtoms ((bits b).map (P.val x)) := by
  letI := bits_no_point b a hb ha
  filter_upwards [P.inj] with x h
  exact Transport.atomless_map _ univ (by simp) _ (P.val x).continuous.measurable h.injOn

variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

open Coupled in
theorem stone_code (F : Grove f → C(Bits,Bits)) (mF : Measurable F)
    (h : ∀ᶠ x in residual (Grove f), Function.Injective (F x)) :
    ∃ P : CantorCode (GroveBA f), ∀ n, evaluated f b a F mF n = P.run b a n := by
  let e := evIso (catIso (Grove f))
  letI := cantor_maps_standard
  have r : Measurable[(space (e := e)).comap right] F := by
    rw [right_induces]; exact mF
  obtain ⟨G,mG,eq⟩ := r.exists_eq_measurable_comp
  subst F
  have ok : ∀ᶠ x in residual (Point (GroveBA f)), Function.Injective (G (left x)) :=
    (same e (mG cantor_maps_injective)).mpr h
  let A : CantorCode (GroveBA f) := ⟨G ∘ left,mG.comp (left_meas e),ok⟩
  refine ⟨A,fun n => ?_⟩
  apply (sections (inputs b a Unit) (Grove f)).injective
  rw [evaluated,joint_val]
  exact (step_read e _ (code_test mG n)).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
