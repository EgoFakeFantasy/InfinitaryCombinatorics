import Formalizations.UniversalNull.CategorySections
import Formalizations.UniversalNull.PrefixBase

/-! Restrict a nonzero invariant joint event to a single component.
The finite-input forest theorem then supplies a sampled rectangle. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity


variable {D : Type u} {C : D → Type u} [∀ i, TopologicalSpace (C i)] [∀ i, CompactSpace (C i)]
    {I : Type} [Fintype I]


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]

theorem raw_section_action (v : Extension (inputs b a I) (CatBA (World Z))) (g : Move) :
    sections (inputs b a I) (World Z)
      (((rawForest Z).act.append (tupleMotion b a hb ha I)).map g v) =
    diagonalIso b a hb ha g⁻¹ (sections (inputs b a I) (World Z) v) := by
  obtain ⟨_,m,rfl⟩ := joint_rep _ v
  rw [SpaceAction.joint_motion,joint_val,joint_val]
  rfl

include hb ha in
theorem raw_fixed_piece [Nonempty Z] (v : Extension (inputs b a I) (CatBA (World Z)))
    (n : v ≠ ⊥)
    (fix : ∀ g, ((rawForest Z).act.append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ t : I → Label Z, catJoint (inputs b a I) (measurable_reads t) ≠ ⊥ ∧
      catJoint (inputs b a I) (measurable_reads t) ≤ v := by
  let e := sections (inputs b a I) (World Z)
  have h : fixedEvent b a hb ha (e v) := by
    intro g
    have m := raw_section_action b a hb ha v g⁻¹
    rw [fix,inv_inv] at m
    exact m.symm
  by_contra! none
  apply n
  apply bot_unique
  apply e.le_iff_le.mp
  apply ((fixed_lub b a hb ha (e v)).mp h).2
  rintro _ ⟨l,t,rfl⟩
  have eq : e (catJoint (inputs b a I) (measurable_reads t)) = sampleVal b a t := joint_val _ _
  rw [← eq] at l ⊢
  exact e.monotone (le_of_eq (by
    by_contra off
    exact none t off (e.le_iff_le.mp l)))

include hb ha in
theorem Atlas.fixed_piece [∀ i, Nonempty (C i)] (v : Extension (inputs b a I) (CatBA (Atlas C)))
    (n : v ≠ ⊥)
    (fix : ∀ g, ((Atlas.motion C).act.append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ i, ∃ t : I → Label (C i), catJoint (inputs b a I) (measurable_reads t) ≠ ⊥ ∧
      catJoint (inputs b a I) (measurable_reads t) ≤ rebase _ (Atlas.inc i).up v := by
  obtain ⟨i,h⟩ := Atlas.joint_detects n
  refine ⟨i,raw_fixed_piece b a hb ha _ h ?_⟩
  intro g
  rw [append_natural (Atlas.motion C).act _ (rawForest (C i)).act _
    (fun k x => (Atlas.inc_action i k x).symm),fix]

section
variable {W : Type u} [TopologicalSpace W]

theorem reads_map (d : Z → W) (x : World Z) (y : I → Input)
    (s : I → Label Z) (t : I → Label W)
    (e : ∀ i z, d z ∈ (t i).val ↔ z ∈ (s i).val) :
    reads (forestMap d x) y t ↔ reads x y s := by
  constructor
  · intro h i
    obtain ⟨c,w,k⟩ := h i
    exact ⟨c,w,fun z hz => (e i _).mp (k z hz)⟩
  intro h i
  obtain ⟨c,w,k⟩ := h i
  exact ⟨c,w,fun z hz => (e i _).mpr (k z hz)⟩

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
