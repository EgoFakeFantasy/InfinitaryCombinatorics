import Formalizations.UniversalNull.TableDecisions

/-! The actual pin integral is measurable even for an arbitrary
Boolean test on finitely many labels and a Borel mask. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u


variable {Z ι G E J : Type*} [TopologicalSpace Z] {ν : Measure Input} {c : ι → Cell}

theorem seen_meas (t : Label Z) :
    MeasurableSet {p : World Z × Input | seen p.1 p.2 t} := by
  have eq : {p : World Z × Input | seen p.1 p.2 t} = ⋃ d, mark t d ×ˢ cyl d := by
    ext p
    simp [seen,and_comm]
  rw [eq]
  exact MeasurableSet.iUnion fun d => (mark_open _ _).measurableSet.prod (cyl_measurable _)

theorem pattern_meas {X : Type*} [MeasurableSpace X] [Countable G] [Countable J]
    (P : X → G → J → Prop) (m : ∀ i j, MeasurableSet {x | P x i j}) (a : G → J → Prop) :
    MeasurableSet {x | P x = a} := by
  have eq : {x | P x = a} = ⋂ i, ⋂ j, {x | P x i j ↔ a i j} := by
    ext x
    simp [funext_iff]
  rw [eq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : a i j
  · simpa [h] using m i j
  simp only [h,iff_false]
  exact (m i j).compl

theorem table_test {X : Type*} [MeasurableSpace X] [Finite G] [Finite E] [Finite J]
    (P : X → G → J → Prop) (Q : X → E → J → Prop)
    (hP : ∀ i j, MeasurableSet {x | P x i j}) (hQ : ∀ i j, MeasurableSet {x | Q x i j})
    (test : (G → J → Prop) → (E → J → Prop) → Prop) :
    MeasurableSet {x | test (P x) (Q x)} := by
  classical
  have eq : {x | test (P x) (Q x)} =
      ⋃ a, ⋃ d, ⋃ (_ : test a d), {x | P x = a} ∩ {x | Q x = d} := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun _ => (pattern_meas P hP a).inter (pattern_meas Q hQ d)

theorem pinMass_meas [Finite G] [Finite E] [Finite J] (s : Installed Z ν c)
    (t : J → Label Z) (μ₁ : Measure (G → Input)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (E → Input)) [IsProbabilityMeasure μ₂] {H : Set (E → Input)} (mH : MeasurableSet H)
    (test : (G → J → Prop) → (E → J → Prop) → Prop) :
    Measurable (pinMass s t μ₁ μ₂ H test) := by
  let X := World Z × (G → Input) × (E → Input)
  let P := fun x : X => fun i j => seen x.1 (x.2.1 i) (t j)
  let Q := fun x : X => fun i j => seen x.1 (rekey s.d (x.2.2 i)) (t j)
  have p (i j) : MeasurableSet {x | P x i j} := by
    have f : Measurable (fun x : X => (x.1,x.2.1 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    exact (seen_meas (t j)).preimage f
  have q (i j) : MeasurableSet {x | Q x i j} := by
    have f : Measurable (fun x : X => (x.1,rekey s.d (x.2.2 i))) :=
      measurable_fst.prodMk (s.embedding.measurable.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd)))
    exact (seen_meas (t j)).preimage f
  have r : MeasurableSet {x : X | x.2.2 ∈ H} := (measurable_snd.comp measurable_snd) mH
  exact measurable_measure_prodMk_left (ν := μ₁.prod μ₂) (r.inter (table_test P Q p q test))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
