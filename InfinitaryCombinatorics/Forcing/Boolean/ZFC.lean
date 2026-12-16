import InfinitaryCombinatorics.Forcing.Boolean.Transfer
import InfinitaryCombinatorics.Forcing.Boolean.Soundness
import YesMetaZFC.Model.Boolean.ZFC

/-! The upstream graph proof covers each Project axiom, including the
parameterized separation and collection schemes and choice. The comparison
theorem transfers those values to the native Mathlib algebra. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.Model.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable (B : Type u) [CompleteBooleanAlgebra B]

theorem zfc_top (s : Sentence) (hs : ZFC s) : sentence B s = ⊤ := by
  let x : Name B := Classical.choice inferInstance
  let ρ : Assignment B 0 := ⟨Fin.elim0, fun _ => x⟩
  let τ : BV_project.Env (algebra B) 0 := ⟨Fin.elim0, fun _ => encode x⟩
  have h : Agree ⊤ ρ (readEnv τ) :=
    ⟨fun i => Fin.elim0 i, fun _ => (represented x).ge⟩
  have e : value ρ s.formula = value (readEnv τ) s.formula := by
    simpa only [top_inf_eq] using subst_value s.formula h
  change value ρ s.formula = ⊤
  rw [e, graph_value]
  exact ((algebra B).top_le_iff _ |>.mp (project_zfc (algebra B) s hs τ)).trans algebra_top

theorem zfc_sound {s : Sentence} (d : Derives ZFC s) : sentence B s = ⊤ :=
  top_unique (sound (fun t ht => (zfc_top B t ht).ge) d)

variable {B}

theorem Point.models_zfc (U : Point B) : U.model.Models ZFC :=
  U.models U.top fun s hs => (zfc_top B s hs).ge

/-- Host-level syntactic consistency at a positive sentence value. -/
theorem zfc_consistent_insert {s : Sentence} (hs : sentence B s ≠ ⊥) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert s ZFC) :=
  consistent_insert (zfc_top B) hs

end InfinitaryCombinatorics.Forcing.Boolean
