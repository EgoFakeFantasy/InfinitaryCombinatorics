import Formalizations.UniversalNull.InputWords
import Formalizations.UniversalNull.GroundLimsup

/-! The joint algebra uses the residual filter outside and the measure
filter inside. Thus the common random point avoids every old null hull. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable {Q R : Type u} [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra R]

variable {μ : Measure Bits} [IsProbabilityMeasure μ]

def guardEvent (H : NullHull 0 Q) (j n : ℕ) : Set (Point Q × Bits) :=
  ⋃ W : Window, (traceSet (H.val j n W)) ×ˢ (W : Set Bits)

theorem guardEvent_meas (H : NullHull 0 Q) (j n : ℕ) : MeasurableSet (guardEvent H j n) := by
  letI := countable_windows
  exact MeasurableSet.iUnion fun W =>
    (trace_open _).measurableSet.prod W.isClopen.isOpen.measurableSet

theorem guardEvent_le (H : NullHull 0 Q) (j n : ℕ) :
    (H.up (extend μ Q)).approx (inputWord μ Q) j n ≤
      joint (μ := μ) (guardEvent_meas H j n) := by
  refine iSup_le fun W => (inf_le_inf_left _ (inputWord_window μ W)).trans ?_
  change extend μ Q (H.val j n W) ⊓ inputEvent μ Q (W : Set Bits) ≤ _
  apply (present μ Q).le_iff_le.mp
  rw [InfHomClass.map_inf,inputEvent_eq W.isClopen.isOpen.measurableSet,
    joint,OrderIso.apply_symm_apply]
  change base μ Q _ ⊓ _ ≤ _
  rw [base_eq]
  exact Eventually.of_forall fun z h => mem_iUnion.mpr ⟨W,h⟩

theorem BoundedHull.guard_avoids (L : BoundedHull Q)
    (k : L.bound = WindowBound.constant Q μ) :
    (L.shell.up (extend μ Q)).belongs (inputWord μ Q) = ⊥ := by
  let a := (L.shell.up (extend μ Q)).belongs (inputWord μ Q)
  obtain ⟨S,m,t⟩ := event_rep _ (present μ Q a)
  have h (j : ℕ) : ∀ᶠ z in order μ Q, z ∈ S → z ∈ ⋃ n, guardEvent L.shell j n := by
    apply (event_le _ (hs := m) (ht := MeasurableSet.iUnion (guardEvent_meas L.shell j))).mp
    rw [t]
    apply (present μ Q).le_symm_apply.mpr
    change a ≤ joint (MeasurableSet.iUnion (guardEvent_meas L.shell j))
    rw [joint_union (m := guardEvent_meas L.shell j)]
    exact (iInf_le _ j).trans (iSup_mono fun n => guardEvent_le _ _ _)
  have z : ∀ᶠ x in residual (Point Q), ∀ᶠ y in ae μ, ∀ j,
      (x,y) ∈ S → (x,y) ∈ ⋃ n, guardEvent L.shell j n :=
    eventually_curry_iff.mp (eventually_countable_forall.mpr h)
  apply bot_unique
  change a ≤ ⊥
  apply (present μ Q).le_iff_le.mp
  rw [← t,BotHomClass.map_bot]
  apply (event_le _ (hs := m) (ht := MeasurableSet.empty)).mpr
  apply eventually_curry_iff.mpr
  filter_upwards [z,L.valid,L.shell.decides] with x b valid read
  have v := valid μ (k.symm ▸ WindowBound.constant_reads _ _)
  have null : ∀ᵐ y ∂μ, y ∉ hullSet (L.shell.read x) := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using v.null
  filter_upwards [b,null] with y d miss
  intro l
  apply False.elim (miss ?_)
  apply mem_iInter.mpr
  intro j
  obtain ⟨n,p⟩ := mem_iUnion.mp (d j l)
  obtain ⟨W,hx,hy⟩ := mem_iUnion.mp p
  exact mem_iUnion.mpr ⟨n,by rw [(read j n W).mp hx]; exact hy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
