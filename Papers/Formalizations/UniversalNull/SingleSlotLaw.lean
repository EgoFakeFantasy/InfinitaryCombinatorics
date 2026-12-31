import Formalizations.UniversalNull.SamplerData
import Formalizations.UniversalNull.SinglePin

/-! Evaluation of one pinned input extracted from a larger tuple.
The choice of the rekeying on the other coordinates disappears. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

variable {Y : Type u} [CompleteBooleanAlgebra Y]

theorem mass_base_full {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Y) :
    massAt μ univ (extend μ Y y) = bit (traceSet y) := by
  unfold massAt
  rw [integrate_trace,inf_comm]
  change (fun u => (distribution μ Y).p u (base μ Y y ⊓ test μ Y univ)) = _
  rw [(distribution μ Y).old y MeasurableSet.univ,measure_univ]
  simp only [one_mul]
  rfl

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem one_cylinder (c : Unit → Cell) : singleEquiv ⁻¹' rectangle c = cyl (c ()) := by
  ext z
  exact ⟨fun h => h () trivial,fun h i _ => by cases i; exact h⟩

include hb ha in
theorem one_pinLaw (c : Unit → Cell) (R : Set (Unit → Input)) (m : MeasurableSet R) :
    pinLaw b c R = law b a (cyl (c ()) ∩ singleEquiv ⁻¹' R) / law b a (cyl (c ())) := by
  rw [pin_normalize b a hb ha c,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply m,
    ← (single_law b a).map_eq,Measure.map_apply singleEquiv.measurable (rectangle_meas c),
    Measure.map_apply singleEquiv.measurable (m.inter (rectangle_meas c)),
    preimage_inter,one_cylinder,inter_comm,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 700000 in
theorem one_slotLaw (J : Type) [Fintype J] (c : Unit → Cell) (d : ℕ → Cell)
    (v : Extension (inputs b a Unit) Y) :
    massAt ((pinLaw b c).prod (inputs b a J)) (univ ×ˢ univ)
      (pinImage b a hb ha c J d Y (pickInputs b a (inLeft Unit J) Y v)) =
    fun y => (distribution (law b a) Y).slot (cyl (c ())) y (singleIso b a Y v) := by
  obtain ⟨E,m,e⟩ := event_rep _ (present (inputs b a Unit) Y v)
  obtain ⟨V⟩ := reading_exists (truthInv Y)
  have n : law b a (cyl (c ())) ≠ 0 := fun h =>
    (mass_pos b a hb ha _).ne' ((measureReal_eq_zero_iff).mpr h)
  let L := (pinLaw b c).prod (inputs b a J)
  let P := distribution L Y
  have h : (fun y => (distribution (law b a) Y).slot (cyl (c ())) y (singleIso b a Y v)) =
      V.value (fun y => pinLaw b c (fibre E y)) := by
    change (fun y => (distribution (law b a) Y).slot (cyl (c ())) y
      (rekeyInput singleEquiv.measurable (single_law b a).quasiMeasurePreserving Y
        (present _ Y v))) = _
    rw [← e,rekey_eq,← Law.slot_rep _ V _ (cyl_measurable _) n]
    apply congrArg V.value
    funext y
    exact (one_pinLaw b a hb ha c _ (measurable_prodMk_left m)).symm
  rw [h]
  symm
  apply V.represent (integrate_cont _ _ _ _)
  rw [integrate_trace,test_eq _ _ (MeasurableSet.univ.prod MeasurableSet.univ)]
  let S := {z : Point Y × ((Unit → Input) × (J → Input)) | (z.1,z.2.1) ∈ E}
  have ms : MeasurableSet S := (measurable_fst.prodMk measurable_snd.fst) m
  have rep : present L Y (pinImage b a hb ha c J d Y
      (pickInputs b a (inLeft Unit J) Y v)) = event _ S ms := by
    unfold pinImage pickInputs
    rw [changeInput_eq,changeInput_eq,← e,rekey_eq,rekey_eq]
    rfl
  rw [rep]
  filter_upwards [P.mass _ ((measurable_snd (MeasurableSet.univ.prod MeasurableSet.univ)).inter ms)]
    with y hy
  refine hy.trans ?_
  have eq : fibre (Prod.snd ⁻¹' (univ ×ˢ univ) ∩ S) y = fibre E y ×ˢ (univ : Set (J → Input)) :=
    Set.ext fun z => ⟨fun a => ⟨a.2,trivial⟩,fun a => ⟨⟨trivial,trivial⟩,a.1⟩⟩
  rw [eq,Measure.prod_prod,measure_univ,mul_one]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
