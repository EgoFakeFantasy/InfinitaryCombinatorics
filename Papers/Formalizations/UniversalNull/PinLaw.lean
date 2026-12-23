import Formalizations.UniversalNull.MountedColumns

/-! Normalized cylinder laws, tuple rekeying and the joint law used in
the forward identity. The proof works also for empty tuples. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

def pinLaw (b : Measure Bool) [IsProbabilityMeasure b] (c : I → Cell) :=
  (Measure.pi fun _ : I => bits b).map (fill c)

instance pin_probability (c : I → Cell) : IsProbabilityMeasure (pinLaw b c) :=
  ⟨by rw [pinLaw,Measure.map_apply (measurable_fill c) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem pin_full (c : I → Cell) : pinLaw b c (rectangle c) = 1 := by
  have e : fill c ⁻¹' rectangle c = univ :=
    eq_univ_of_forall fun y i _ => put_mem (c i) (y i)
  rw [pinLaw,Measure.map_apply (measurable_fill c) (rectangle_meas c),e,measure_univ]

include hb ha in
theorem pin_normalize (c : I → Cell) :
    pinLaw b c = (inputs b a I (rectangle c))⁻¹ • (inputs b a I).restrict (rectangle c) := by
  have n : inputs b a I (rectangle c) ≠ 0 := fun h =>
    (rectangle_pos b a hb ha c).ne' ((measureReal_eq_zero_iff).mpr h)
  rw [restrict_rectangle,smul_smul,ENNReal.inv_mul_cancel n (measure_ne_top _ _),one_smul]
  rfl

include hb ha in
theorem pin_ac (c : I → Cell) : pinLaw b c ≪ inputs b a I := by
  intro K zero
  rw [pin_normalize b a hb ha,smul_apply,Measure.restrict_apply' (rectangle_meas _),
    measure_mono_null inter_subset_left zero,smul_zero]

def rekeyMany (d : ℕ → Cell) (x : I → Input) : I → Input := rekey d ∘ x

omit [Fintype I] in
theorem many_meas (d : ℕ → Cell) : Measurable (rekeyMany (I := I) d) :=
  Measurable.of_eval fun i => (rekey_measurable d).comp (measurable_pi_apply i)

omit [Fintype I] in
theorem many_root (d : ℕ → Cell) (k : I → ℕ) :
    rekeyMany d ∘ fill (root ∘ k) = fill (d ∘ k) := by
  funext x i
  simp [fill,rekeyMany,rekey,put,root]

include hb ha in
theorem many_ns (d : ℕ → Cell) :
    QuasiMeasurePreserving (rekeyMany d) (inputs b a I) (inputs b a I) := by
  refine ⟨(many_meas d).aemeasurable,?_⟩
  intro S n
  let μ := inputs b a I
  let K := toMeasurable μ S
  have m : MeasurableSet K := measurableSet_toMeasurable _ _
  have z : μ K = 0 := (measure_toMeasurable S).trans n
  apply measure_mono_null (subset_toMeasurable μ S)
  rw [Measure.map_apply (many_meas d) m]
  have cover : (⋃ k : I → ℕ, rectangle (root ∘ k)) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨fun i => (x i).1,fun i _ => (mem_root _ _).mpr rfl⟩
  rw [← inter_univ (rekeyMany d ⁻¹' K),← cover,inter_iUnion,measure_iUnion_null_iff]
  intro k
  rw [← Measure.restrict_apply ((many_meas d) m),restrict_rectangle,smul_apply,
    Measure.map_apply (measurable_fill _) ((many_meas d) m),← preimage_comp,many_root,
    ← Measure.map_apply (measurable_fill _) m]
  exact (congrArg (fun r : ℝ≥0∞ => μ (rectangle (root ∘ k)) • r)
    (pin_ac b a hb ha (d ∘ k) z)).trans (smul_zero _)

def joinInputs (I J : Type) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => Input)).symm

theorem join_preserving : MeasurePreserving (joinInputs I J)
    ((inputs b a I).prod (inputs b a J)) (inputs b a (I ⊕ J)) :=
  measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => law b a)

def pinTuple (I J : Type) (d : ℕ → Cell) := joinInputs I J ∘ Prod.map id (rekeyMany d)

omit [Fintype I] [Fintype J] in
theorem pin_meas (d : ℕ → Cell) : Measurable (pinTuple I J d) :=
  (joinInputs I J).measurable.comp (measurable_id.prodMap (many_meas d))

include hb ha in
theorem pin_ns (c : I → Cell) (d : ℕ → Cell) : QuasiMeasurePreserving (pinTuple I J d)
    ((pinLaw b c).prod (inputs b a J)) (inputs b a (I ⊕ J)) := by
  apply (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving.comp
  refine ⟨(measurable_id.prodMap (many_meas d)).aemeasurable,?_⟩
  rw [← Measure.map_prod_map _ _ measurable_id (many_meas d),Measure.map_id]
  exact (pin_ac b a hb ha c).prod (many_ns (I := J) b a hb ha d).absolutelyContinuous

def pinImage (c : I → Cell) (J : Type) [Fintype J] (d : ℕ → Cell)
    (A : Type u) [CompleteBooleanAlgebra A] :=
  changeInput (pin_meas d) (pin_ns (J := J) b a hb ha c d) A

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
