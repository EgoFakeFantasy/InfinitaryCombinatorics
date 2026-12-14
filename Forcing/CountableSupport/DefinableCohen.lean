import Presentation

/-! Test the semantic route on the Cohen poset with omega many rows.
This proof does not use any upstream Cohen name construction. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Definable

noncomputable def omegaCohen : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (.conj (cohen_m .newest (.bound 2) (.bound 3)) (top_m (.bound 2) (.bound 3) (.bound 1)))) }

theorem omegaCohen_iff (η : Env M 3) :
    Formula.satisfies η omegaCohen.code.erase ↔ ∃ w, M.IsOmega w ∧
      Cohen_spec_d pairs w (η.bound 1) (η.bound 2) ∧
      Top_d (M := M) (η.bound 1) (η.bound 2) (η.bound 0) := by
  simp only [omegaCohen, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, cohen_sat_l pairs Z.1, top_sat_l Z.1]
  rfl

/-- The same semantic obligations that can be used for definable tree and
reservoir forcings. No assumptions on the ground continuum are made. -/
theorem omegaCohen_spec : Presentation.{u} omegaCohen := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro N C η
    have H := ZFC.models_zf_l C
    let J := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP H))
    obtain ⟨w, hw⟩ := ZF.exists_omega H
    obtain_dep ⟨A, T, spec⟩ := cohen_spec_exists_l J H w
    obtain_dep ⟨_, t, ht, top⟩ := cohen_spec_top_l J H spec
    exact ⟨T, A, t, (omegaCohen_iff C _).mpr ⟨w, hw, spec, ht, top⟩⟩
  · intro N C η η' h h'
    obtain_dep ⟨w, hw, spec, top⟩ := (omegaCohen_iff C η).mp h
    obtain_dep ⟨w', hw', spec', top'⟩ := (omegaCohen_iff C η').mp h'
    have same := C.1.eq_of_same_members w w' (fun x => ⟨hw.2 w' hw'.1 x, hw'.2 w hw.1 x⟩)
    subst w'
    obtain ⟨ha, ht⟩ := cohen_spec_unique_l _ C.1 spec spec'
    rw [← ha, ← ht] at top'
    exact ⟨ht, ha, cohen_spec_top_unique_l _ C.1 spec top top'⟩
  · intro N C η h
    obtain_dep ⟨w, _, spec, top⟩ := (omegaCohen_iff C η).mp h
    obtain_dep ⟨ν, hν, O, _, cc, _⟩ := cohen_spec_forcing_l N C spec
    exact ⟨(cohen_spec_top_l _ (ZFC.models_zf_l C) spec).1, top, ν, hν, ccc_proper_l O C hν cc⟩

theorem omegaCohen_model {ω γ cf} (hw : M.IsOmega ω)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ δ b F G D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (nameSchema omegaCohen)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Proper_d pairs ω D V D ∧
      Generic_d M D V D U ∧ Reads Z ω γ F G b D V U :=
  model Z omegaCohen omegaCohen_spec.projections hw hc large enum onto

end Definable

end InfinitaryCombinatorics.CountableSupport
