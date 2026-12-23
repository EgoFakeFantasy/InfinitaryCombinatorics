import Formalizations.UniversalNull.GroveSampling
import Formalizations.UniversalNull.TupleColumns
import Formalizations.UniversalNull.SampleInjections

/-! Sampling commutes with every injection of the random positions
and with the inclusion of the common prefix. -/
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

variable {I J K : Type}
variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable (d : I ↪ J) (p : FibreRow R T I)

open Classical in
def FibreRow.push : FibreRow R T J :=
  ⟨p.root,fun j => if h : ∃ i, d i = j then p.slot h.choose else allLabels _⟩

theorem FibreRow.push_in (i : I) : (p.push d).slot (d i) = p.slot i := by
  have h : ∃ j, d j = d i := ⟨i,rfl⟩
  simp only [push,dite_eq_left h,d.injective h.choose_spec]

theorem FibreRow.push_out {j} (h : j ∉ range d) : (p.push d).slot j = allLabels _ := by
  simp only [push,dite_eq_right (show ¬∃ i, d i = j from h)]

theorem FibreRow.pick_holds (z : FibrePoint f J) :
    (p.push d).holds f z ↔ p.holds f (FibrePoint.pick f d z) := by
  refine and_congr_right fun _ => ⟨fun h i => ?_,fun h j => ?_⟩
  · have k := h (d i)
    rw [push_in] at k
    exact k
  by_cases e : j ∈ range d
  · obtain ⟨i,rfl⟩ := e
    rw [push_in]
    exact h i
  rw [push_out _ _ e]
  exact mem_univ _

theorem FibreRow.pick_reads (x : Grove f) (y : J → Input) :
    (x,y) ∈ (p.push d).readSet f ↔ (x,y ∘ d) ∈ p.readSet f := by
  refine and_congr_right fun _ => ⟨fun h i => ?_,fun h j => ?_⟩
  · have k := h (d i)
    rw [push_in] at k
    exact k
  by_cases e : j ∈ range d
  · obtain ⟨i,rfl⟩ := e
    rw [push_in]
    exact h i
  rw [push_out _ _ e]
  exact ⟨⟨0,code 0 (y j)⟩,rfl,fun _ _ => mem_univ _⟩

variable [Fintype I] [Fintype J]

theorem FibreRow.push_val : tupleMap f d (p.val f) = (p.push d).val f := by
  rw [tupleMap,FibreRow.val,FibreRow.val,OpenArrow.up_open]
  exact region_eq _ _ (Set.ext fun z => (p.pick_holds f d z).symm)

theorem groveJ_pick (x : TupleBA f I) :
    pickInputs b a d _ (groveJ f hi b a hb ha I x) =
      groveJ f hi b a hb ha J (tupleMap f d x) := by
  refine DFunLike.congr_fun (complete_ext _ (tuple_span f)
    ((pickInputs b a d _).comp (groveJ f hi b a hb ha I))
    ((groveJ f hi b a hb ha J).comp (tupleMap f d)) ?_) x
  intro q
  apply (sections (inputs b a J) (Grove f)).injective
  rw [CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,FibreRow.push_val,groveJ_read]
  have m := tuple_law b a d
  refine (onSpace_input (catIso (Grove f)) m.measurable m.quasiMeasurePreserving _
    (q.meas f) (groveJ_read f hi b a hb ha q)).trans ?_
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w => propext (q.pick_reads f d w.1 w.2).symm

def baseRow (I : Type) (r : R) : FibreRow R T I := ⟨r,fun _ => allLabels _⟩

theorem baseRow_val (r : R) : (baseRow (T := T) I r).val f = tupleBase f I r := by
  change _ = region ((trace_open r).preimage (FibrePoint.root_cont f))
  rw [FibreRow.val]
  exact region_eq _ _ (Set.ext fun z => ⟨fun h => h.1,fun h => ⟨h,fun _ => trivial⟩⟩)

theorem groveJ_base (I : Type) [Fintype I] (r : R) :
    groveJ f hi b a hb ha I (tupleBase f I r) = extend _ _ (Grove.base f r) := by
  apply (sections (inputs b a I) (Grove f)).injective
  rw [← baseRow_val,groveJ_read]
  have h := ((trace_open r).preimage (Grove.root_cont (f := f))).measurableSet
  refine Eq.trans ?_ (onSpace_base (catIso (Grove f)) (inputs b a I) (Grove.base f r) h rfl).symm
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun w => propext ⟨fun k => k.1,fun k => ⟨k,fun i => ?_⟩⟩
  exact ⟨⟨0,code 0 (w.2 i)⟩,rfl,fun _ _ => mem_univ _⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
