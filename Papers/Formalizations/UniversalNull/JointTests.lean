import Formalizations.UniversalNull.CompactTruth
import Formalizations.UniversalNull.SamplerActivation

/-! A representation of joint events closed under the countable
operations used for names of closed sets and their membership tests. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v w : Extension μ M} {E F : Set (Point M × Ω)}

def JointSet (v : Extension μ M) (E : Set (Point M × Ω)) :=
  ∃ m : MeasurableSet E, present μ M v = event _ _ m

theorem JointSet.compl (h : JointSet v E) : JointSet vᶜ Eᶜ := by
  obtain ⟨m,e⟩ := h
  refine ⟨m.compl,?_⟩
  rw [map_compl',e]
  rfl

theorem JointSet.union (h : JointSet v E) (k : JointSet w F) : JointSet (v ⊔ w) (E ∪ F) := by
  obtain ⟨m,e⟩ := h
  obtain ⟨n,d⟩ := k
  refine ⟨m.union n,?_⟩
  rw [SupHomClass.map_sup,e,d]
  rfl

theorem JointSet.inter (h : JointSet v E) (k : JointSet w F) : JointSet (v ⊓ w) (E ∩ F) := by
  obtain ⟨m,e⟩ := h
  obtain ⟨n,d⟩ := k
  refine ⟨m.inter n,?_⟩
  rw [InfHomClass.map_inf,e,d]
  rfl

variable {ι : Type} [Countable ι] {z : ι → Extension μ M} {D : ι → Set (Point M × Ω)}

theorem JointSet.all (h : ∀ i, JointSet (z i) (D i)) : JointSet (⨅ i, z i) (⋂ i, D i) := by
  choose m e using h
  refine ⟨MeasurableSet.iInter m,le_antisymm ?_ ?_⟩
  · obtain ⟨S,a,t⟩ := event_rep _ (present μ M (⨅ i, z i))
    rw [← t]
    have b (i) : event (order μ M) _ a ≤ event (order μ M) _ (m i) := by
      rw [t,← e]; exact (present μ M).monotone (iInf_le z i)
    apply (event_le _).mpr
    filter_upwards [eventually_countable_forall.mpr (fun i => (event_le _).mp (b i))] with x k
    exact fun hx => mem_iInter.mpr fun i => k i hx
  rw [← OrderIso.symm_apply_le]
  apply le_iInf
  intro i
  rw [OrderIso.symm_apply_le,e]
  exact (event_le _).mpr (Eventually.of_forall fun _ k => mem_iInter.mp k i)

theorem JointSet.any (h : ∀ i, JointSet (z i) (D i)) : JointSet (⨆ i, z i) (⋃ i, D i) := by
  have t := (JointSet.all (fun i => (h i).compl)).compl
  simpa only [compl_iInf,compl_iInter,compl_compl] using t

theorem JointSet.old (μ : Measure Ω) [IsProbabilityMeasure μ] (u : M) :
    JointSet (extend μ M u) (Prod.fst ⁻¹' traceSet u) :=
  ⟨measurable_fst (trace_open _).measurableSet,rfl⟩

theorem JointSet.input {H : Set Ω} (mH : MeasurableSet H) :
    JointSet (inputEvent μ M H) (Prod.snd ⁻¹' H) :=
  ⟨measurable_snd mH,inputEvent_eq mH⟩

theorem JointSet.projection (h : JointSet v E) :
    ∀ᶠ x in residual (Point M), x (project (extend μ M) v) ↔ 0 < μ (fibre E x) := by
  obtain ⟨m,e⟩ := h
  filter_upwards [(fullProbability μ M).property.support v,(distribution μ M).mass _ m]
    with x a b
  change 0 < (distribution μ M).p x (present μ M v) ↔ _ at a
  rwa [e,b,iff_comm] at a

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
