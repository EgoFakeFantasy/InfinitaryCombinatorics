import Formalizations.UniversalNull.AtlasSections
import Formalizations.UniversalNull.ColourProjection

/-! Lift a sampled rectangle selected on one component of the finite
observation to a joint event cutting out exactly that component. -/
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
variable (s : Finset T)

variable {I : Type} [Fintype I] (i : Palettes f s) (t : I → Label (paletteSet f s i))


def wideLabel (k : I) : Label (Colours s) :=
  ⟨Subtype.val '' (t k).val,isClopen_discrete _⟩

def flatTree (p : Observations f s) : World (Colours s) := ⟨obsColour f s p⟩

theorem flat_cont : Continuous (flatTree f s) :=
  (continuous_sigma_iff (σ := fun j => World (paletteSet f s j))).mpr fun _ =>
    forestMap_cont _ continuous_subtype_val

def tileRead : Set (Observations f s × (I → Input)) :=
  {p | p.1.1 = i ∧ reads (flatTree f s p.1) p.2 (wideLabel f s i t)}

theorem tile_meas : MeasurableSet (tileRead f s i t) := by
  have h : IsOpen {p : Observations f s | p.1 = i} := by
    apply Atlas.isOpen.mpr
    intro j
    by_cases e : j = i
    · exact show IsOpen {p : World (paletteSet f s j) | j = i} by simp [e]
    exact show IsOpen {p : World (paletteSet f s j) | j = i} by simp [e]
  exact (measurable_fst h.measurableSet).inter
    (((flat_cont f s).measurable.prodMap measurable_id) (measurable_reads (wideLabel f s i t)))

variable (μ : Measure (I → Input)) [IsProbabilityMeasure μ]

def tileEvent : Extension μ (earlyBA f s) := catJoint μ (tile_meas f s i t)

theorem tile_selected :
    rebase μ (Atlas.inc i).up (tileEvent f s i t μ) = catJoint μ (measurable_reads t) := by
  rw [tileEvent,OpenArrow.joint_up]
  apply catJoint_eq
  ext p
  change i = i ∧ reads (forestMap Subtype.val p.1) p.2 (wideLabel f s i t) ↔
    reads p.1 p.2 t
  rw [and_iff_right rfl]
  exact reads_map _ _ _ _ _ fun k z => ⟨by
    rintro ⟨x,h,e⟩
    exact Subtype.ext e ▸ h,fun h => ⟨z,h,rfl⟩⟩

theorem tile_other {j : Palettes f s} (e : j ≠ i) :
    rebase μ (Atlas.inc j).up (tileEvent f s i t μ) = ⊥ := by
  rw [tileEvent,OpenArrow.joint_up]
  exact catJoint_empty _ _ (fun _ h => e h.1)


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hb ha in
theorem tile_inside (hi : Function.Injective f)
    (v : Extension (inputs b a I) (earlyBA f s)) (n : v ≠ ⊥)
    (fix : ∀ g, ((Atlas.motion (paletteSet f s)).act.append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ i, ∃ t : I → Label (paletteSet f s i),
      tileEvent f s i t (inputs b a I) ≠ ⊥ ∧ tileEvent f s i t (inputs b a I) ≤ v := by
  letI := palette_live f s hi
  obtain ⟨j,u,k,l⟩ := Atlas.fixed_piece b a hb ha v n fix
  refine ⟨j,u,fun eq => k ?_,Atlas.joint_le _ _ ?_⟩
  · rw [← tile_selected f s j u,eq,BotHomClass.map_bot]
  intro z
  by_cases e : z = j
  · subst z
    rwa [tile_selected]
  rw [tile_other _ _ _ _ _ e]
  exact bot_le


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
