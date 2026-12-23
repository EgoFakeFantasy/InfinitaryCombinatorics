import Formalizations.UniversalNull.MassChange
import Formalizations.UniversalNull.DiagonalFrame

/-! The new diagonal coordinate is rekeyed with the same table as
the other extra inputs. The diagram is checked before taking masses. -/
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

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable [Fintype I] [Fintype J] [Fintype K]

def orderPins (K I J : Type) (z : (K → Input) × (I → Input) × (J → Input)) :=
  (z.2.1,joinInputs K J (z.1,z.2.2))

theorem orderPins_law (c : I → Cell) :
    MeasurePreserving (orderPins K I J)
      ((inputs b a K).prod ((pinLaw b c).prod (inputs b a J)))
      ((pinLaw b c).prod (inputs b a (K ⊕ J))) :=
  (prod_preserving (MeasurePreserving.id (pinLaw b c)) (join_preserving b a)).comp
    (swap_inside _ _ _)

omit [Fintype K] [Fintype I] [Fintype J] in
theorem orderPins_mask (I : Type) (L : Set (K → Input)) (H : Set (J → Input)) :
    L ×ˢ univ ×ˢ H = orderPins K I J ⁻¹' (univ ×ˢ glueMask L H) := by
  ext z
  change (z.1 ∈ L ∧ z.2.1 ∈ univ ∧ z.2.2 ∈ H) ↔
    (z.2.1 ∈ univ ∧ joinInputs K J (z.1,z.2.2) ∈ joinInputs K J '' (L ×ˢ H))
  simp [Set.mem_image, (joinInputs K J).injective.eq_iff]

omit [Fintype K] [Fintype I] [Fintype J] in
theorem orderPins_point (d : ℕ → Cell) (z : (K → Input) × (I → Input) × (J → Input)) :
    joinInputs K (I ⊕ J) (rekeyMany d z.1,pinTuple I J d z.2) =
      pinTuple I (K ⊕ J) d (orderPins K I J z) ∘ (swapHead K I J).toEmbedding := by
  funext i
  rcases i with (i|i|i) <;> rfl

set_option maxHeartbeats 1200000 in
theorem pin_paths (c : I → Cell) (d : ℕ → Cell)
    (v : Extension (inputs b a (K ⊕ (I ⊕ J))) M) :
    changeInput ((many_meas (I := K) d).prodMap measurable_id)
      (ns_pair (many_meas (I := K) d) (many_ns b a hb ha d) measurable_id
        (QuasiMeasurePreserving.id ((pinLaw b c).prod (inputs b a J)))) M
      (flatten _ _ M (pinImage b a hb ha c J d _ (splitTuple M b a K (I ⊕ J) v))) =
    changeInput (orderPins_law (K := K) (J := J) b a c).measurable
      (orderPins_law b a c).quasiMeasurePreserving M
      (pinImage b a hb ha c (K ⊕ J) d _
        (pickInputs b a (swapHead K I J).toEmbedding M v)) := by
  unfold pinImage pickInputs
  rw [flatten_outer,split_flat]
  apply (present _ M).injective
  simp only [changeInput_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present _ M v)
  rw [← e]
  simp only [rekey_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => congrArg (fun t => (z.1,t) ∈ E) (orderPins_point d z.2)

set_option maxHeartbeats 800000 in
theorem pin_integral (c : I → Cell) (d : ℕ → Cell)
    {L : Set (K → Input)} {H : Set (J → Input)} (l : MeasurableSet L) (m : MeasurableSet H)
    (v : Extension (inputs b a (K ⊕ (I ⊕ J))) M) :
    massAt ((inputs b a K).prod ((pinLaw b c).prod (inputs b a J))) (L ×ˢ univ ×ˢ H)
      (changeInput ((many_meas (I := K) d).prodMap measurable_id)
        (ns_pair (many_meas (I := K) d) (many_ns b a hb ha d) measurable_id
          (QuasiMeasurePreserving.id ((pinLaw b c).prod (inputs b a J)))) M
        (flatten _ _ M (pinImage b a hb ha c J d _ (splitTuple M b a K (I ⊕ J) v)))) =
      massAt ((pinLaw b c).prod (inputs b a (K ⊕ J))) (univ ×ˢ glueMask L H)
        (pinImage b a hb ha c (K ⊕ J) d _
          (pickInputs b a (swapHead K I J).toEmbedding M v)) := by
  rw [pin_paths]
  exact mass_change (orderPins_law b a c) (MeasurableSet.univ.prod (glue_meas l m))
    (orderPins_mask I L H) _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
