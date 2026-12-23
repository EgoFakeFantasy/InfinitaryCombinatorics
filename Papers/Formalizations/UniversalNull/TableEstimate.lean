import Formalizations.UniversalNull.TableCapacity
import Formalizations.UniversalNull.SmallTables
import Formalizations.UniversalNull.SlotHit
import Mathlib.Tactic.DeriveCountable

/-! Bound each parameter of the stationary thinning. In particular a
separate entry is retained for each finite shape and injection. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

open MeasurableSpace Synchronous
universe v
open Birth

deriving instance Countable for PinShape

instance LabelFits.pin : LabelFits PinDomain := by
  have k := LabelFits.counted PinShape
  obtain ⟨e⟩ := k.pack
  exact ⟨⟨(⟨_,PinDomain.shape_injective⟩ : PinDomain ↪ PinShape).trans e⟩⟩

instance LabelFits.pin_maps (a b : PinDomain) : LabelFits (a.1 ↪ b.1) := by
  letI := b.2
  exact LabelFits.counted _

instance LabelFits.windows : LabelFits Window := by
  letI := countable_windows
  exact LabelFits.counted _

instance FitsTable.shifts (μ : Measure Input) (D : Table) :
    FitsTable (TableShift μ D) := by
  have f : Function.Injective (TableShift.d (ν := μ) (D := D)) := by
    rintro ⟨x,_⟩ ⟨y,_⟩ e
    cases e
    rfl
  exact FitsTable.inj f

def Layout.vector (a : Layout.{0}) :=
  (a.listed,a.slots,a.promised,a.main,a.seen,a.prior)

theorem layout_estimate : #Layout.{0} ≤ 2 ^ (𝔠 : Cardinal.{0}) := by
  have h : Function.Injective Layout.vector := by
    intro a b
    cases a
    cases b
    simp only [Layout.vector,Prod.mk.injEq,Layout.mk.injEq]
    exact id
  exact (FitsTable.inj h).bound

theorem promise_estimate (a : Bool) : LabelFits (promiseSet.{0} a) := by
  cases a
  · simp only [promiseSet,Bool.false_eq_true,if_false]
    exact LabelFits.counted _
  · exact LabelFits.label

theorem slot_estimate (a b : Layout.{0}) : LabelFits (a.slots ⊕ b.slots) := by
  apply LabelFits.of_size
  have k (t : Layout.{0}) : #t.slots ≤ 𝔠 :=
    (mk_subtype_le _).trans_eq label_size
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_add (k a) (k b)).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)

theorem item_estimate (a b : Layout.{0}) (i : a.slots ⊕ b.slots) :
    LabelFits ((a.active.stack b.active).items i) := by
  cases i with
  | inl j => exact promise_estimate (a.promised j)
  | inr j => exact promise_estimate (b.promised j)

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 1400000 in
theorem mark_estimate (s : CutLaw) (L : Type) [LabelFits L] :
    FitsTable (MarkTable s L) :=
  FitsTable.inj MarkTable.pack_inj

theorem diagram_estimate (s : CutLaw) (a b : Layout.{0}) :
    FitsTable (DiagramTable s (a.active.stack b.active)) := by
  letI := slot_estimate a b
  letI := item_estimate a b
  letI (i : a.slots ⊕ b.slots) := mark_estimate s ((a.active.stack b.active).items i)
  exact FitsTable.inj DiagramTable.pack_inj

theorem witness_estimate (s : CutLaw) (a b : Layout.{0}) :
    FitsTable (WitnessTable s a b) := by
  letI := diagram_estimate s a b
  exact FitsTable.inj WitnessTable.pack_inj

theorem continuum_enough (s : CutLaw) : EnoughTables s (2 ^ (𝔠 : Cardinal.{0})) := by
  refine ⟨layout_estimate,fun a b => ⟨Set Label.{0},?_,(witness_estimate s a b).pack⟩⟩
  rw [mk_set,label_size]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
