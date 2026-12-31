import Formalizations.UniversalNull.PaletteSection
import Formalizations.UniversalNull.ObservationDensity

/-! Rectangular readings with an explicit prefix condition. The same
rectangles work also for the empty tuple. -/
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

structure FibreRow (R T : Type u) [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (I : Type) where
  root : R
  slot : I → Label (Point T)

structure FibrePoint (f : CompleteLatticeHom R T) (I : Type) where
  root : Point R
  slot : I → Point T
  agree : ∀ i, rootOf f (slot i) = root

variable (q : FibreRow R T I)

def FibreRow.holds (z : FibrePoint f I) : Prop :=
  z.root q.root ∧ ∀ i, z.slot i ∈ (q.slot i).val

def FibreRow.readSet : Set (Grove f × (I → Input)) :=
  {p | p.1.root q.root ∧ reads p.1.tree p.2 q.slot}

variable [Fintype I]

theorem FibreRow.meas : MeasurableSet (q.readSet f) :=
  (measurable_fst (Grove.root_cont.measurable (trace_open q.root).measurableSet)).inter
    ((Grove.tree_cont.measurable.prodMap measurable_id) (measurable_reads q.slot))

variable (μ : Measure (I → Input)) [IsProbabilityMeasure μ]

def FibreRow.sample : Extension μ (GroveBA f) := catJoint μ (q.meas f)

theorem FibreRow.sample_eq : sections μ (Grove f) (q.sample f μ) =
    event _ _ (q.meas f) := joint_val _ _

variable (s : Finset T) (i : Palettes f s) (t : I → Label (paletteSet f s i))

theorem tile_sample :
    ∃ p : FibreRow R T I, rebase μ (earlyMap f s) (tileEvent f s i t μ) = p.sample f μ := by
  obtain ⟨r,e⟩ := (stoneIso R).surjective ⟨_,palette_clopen f s i.val⟩
  have eq : traceSet r = {x | palette f s x = i.val} := congrArg Subtype.val e
  let l : I → Label (Point T) := fun k =>
    ⟨_,(wideLabel f s i t k).property.preimage (colour_cont s)⟩
  refine ⟨⟨r,l⟩,?_⟩
  rw [earlyMap,tileEvent,OpenArrow.joint_up,FibreRow.sample]
  apply catJoint_eq
  ext w
  have h : (observe f s w.1).1 = i ↔ w.1.root r := by
    change (observe f s w.1).1 = i ↔ w.1.root ∈ traceSet r
    rw [eq]
    exact Subtype.ext_iff
  exact and_congr h (reads_map (colour s) w.1.tree w.2 l (wideLabel f s i t)
    (fun _ _ => Iff.rfl))


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha in
theorem sample_inside (hi : Function.Injective f) (v : Extension (inputs b a I) (GroveBA f))
    (nv : v ≠ ⊥)
    (fix : ∀ g, ((Grove.motion f).act.append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ p : FibreRow R T I, p.sample f (inputs b a I) ≠ ⊥ ∧ p.sample f (inputs b a I) ≤ v := by
  obtain ⟨s,z,h,n,l⟩ := old_observation f b a hb ha v nv fix
  obtain ⟨i,t,k,a'⟩ := tile_inside f s b a hb ha hi z
    (fun e => n (by rw [e,BotHomClass.map_bot])) h
  obtain ⟨p,eq⟩ := tile_sample f (inputs b a I) s i t
  refine ⟨p,?_,?_⟩
  · rw [← eq]
    exact fun e => k (rebase_inj _ _ (early_inj f s) (e.trans (BotHomClass.map_bot _).symm))
  rw [← eq]
  exact (OrderHomClass.mono _ a').trans l

theorem FibreRow.invariant (g : Move) :
    ((Grove.motion f).act.append (tupleMotion b a hb ha I)).map g (q.sample f (inputs b a I)) =
      q.sample f (inputs b a I) := by
  rw [FibreRow.sample,SpaceAction.joint_motion]
  apply catJoint_eq
  ext w
  exact and_congr_right fun _ => reads_invariant g⁻¹ w.1.tree w.2 q.slot


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
