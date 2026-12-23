import Formalizations.UniversalNull.ObservationDensity
import Formalizations.UniversalNull.InitialSampling
import Formalizations.UniversalNull.InputNaturality
import Formalizations.UniversalNull.ProductFixedInputs

/-! Inverse images of arbitrary joint Borel sections under open maps.
The section on each open component detects order in the whole extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    [BaireSpace X] [BaireSpace Y] [BaireSpace Z]

open MeasurableSpace
variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]


abbrev sections (X : Type u) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [BaireSpace X] :=
  onSpace (catIso X) μ

def catJoint {E : Set (X × Ω)} (m : MeasurableSet E) : Extension μ (CatBA X) :=
  (sections μ X).symm (event _ E m)

theorem joint_val {E : Set (X × Ω)} (m : MeasurableSet E) :
    sections μ X (catJoint μ m) = event _ E m := (sections μ X).apply_symm_apply _

theorem joint_le {E F : Set (X × Ω)} (m : MeasurableSet E) (n : MeasurableSet F) :
    catJoint μ m ≤ catJoint μ n ↔ ∀ᶠ x in residual X, ∀ᵐ y ∂μ, (x,y) ∈ E → (x,y) ∈ F := by
  rw [← (sections μ X).le_iff_le,joint_val,joint_val,event_le,eventually_curry_iff]

theorem joint_rep (v : Extension μ (CatBA X)) : ∃ E, ∃ m : MeasurableSet E, catJoint μ m = v := by
  obtain ⟨E,m,e⟩ := event_rep _ (sections μ X v)
  exact ⟨E,m,(sections μ X).injective ((joint_val μ m).trans e)⟩

theorem OpenArrow.joint_up (d : OpenArrow X Y) {E : Set (Y × Ω)} (m : MeasurableSet E) :
    rebase μ d.up (catJoint μ m) = catJoint μ ((d.cont.measurable.prodMap measurable_id) m) := by
  have t := tendsto_residual_of_isOpenMap d.cont d.op
  have h := onSpace_change (catIso Y) (catIso X) d.up d.cont.measurable t
    (fun _ => rfl) measurable_id (QuasiMeasurePreserving.id μ) (catJoint μ m)
  rw [change_id,show onSpace (catIso Y) μ (catJoint μ m) = _ from joint_val μ m] at h
  apply (sections μ X).injective
  rw [joint_val]
  exact h

variable {μ}
theorem SpaceAction.joint_motion (s : SpaceAction X) (d : Motion Move Ω μ)
    (g : Move) {E : Set (X × Ω)} (m : MeasurableSet E) :
    (s.act.append d).map g (catJoint μ m) =
      catJoint μ (((s.cont g⁻¹).measurable.prodMap (d.meas g)) m) := by
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (s.act.map g)
  have h := onSpace_change (catIso X) (catIso X) i (s.cont g⁻¹).measurable
    (tendsto_residual_of_isOpenMap (s.cont g⁻¹) (s.op g⁻¹)) (fun _ => rfl)
    (d.meas g) (d.ns g) (catJoint μ m)
  rw [show onSpace (catIso X) μ (catJoint μ m) = _ from joint_val μ m] at h
  apply (sections μ X).injective
  rw [joint_val]
  exact h

variable {I : Type u} {C : I → Type u} [∀ i, TopologicalSpace (C i)] [∀ i, CompactSpace (C i)]

theorem Atlas.joint_detects {v : Extension μ (CatBA (Atlas C))} (nv : v ≠ ⊥) :
    ∃ i, rebase μ (Atlas.inc i).up v ≠ ⊥ := by
  have n : project (extend μ _) v ≠ ⊥ := fun e => nv (bot_unique
    (((project_le _).mp e.le).trans_eq (BotHomClass.map_bot _)))
  obtain ⟨i,h⟩ := Atlas.detects n
  refine ⟨i,fun eq => h ?_⟩
  rw [← project_rebase,eq]
  exact bot_unique ((project_le _).mpr bot_le)

theorem Atlas.joint_le (v w : Extension μ (CatBA (Atlas C)))
    (h : ∀ i, rebase μ (Atlas.inc i).up v ≤ rebase μ (Atlas.inc i).up w) : v ≤ w := by
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra ne
  obtain ⟨i,k⟩ := Atlas.joint_detects ne
  apply k
  rw [InfHomClass.map_inf,map_compl',← disjoint_iff,disjoint_compl_right_iff]
  exact h i



variable (μ) in
theorem catJoint_empty {E : Set (X × Ω)} (m : MeasurableSet E) (h : ∀ x, x ∉ E) :
    catJoint μ m = ⊥ := by
  obtain rfl := Set.eq_empty_iff_forall_notMem.mpr h
  exact (sections μ X).injective ((joint_val μ _).trans (BotHomClass.map_bot _).symm)

variable (μ) in
theorem catJoint_eq {E F : Set (X × Ω)} (m : MeasurableSet E) (n : MeasurableSet F) (e : E = F) :
    catJoint μ m = catJoint μ n := by subst F; rfl

variable (μ) in
theorem catJoint_inter {E F : Set (X × Ω)} (m : MeasurableSet E) (n : MeasurableSet F) :
    catJoint μ (m.inter n) = catJoint μ m ⊓ catJoint μ n :=
  InfHomClass.map_inf (sections μ X).symm (event _ E m) (event _ F n)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
