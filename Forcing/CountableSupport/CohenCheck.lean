import CountableSupport

/-! Exercise the name-to-iteration construction on the upstream Cohen
names. This test uses no assumptions on a history or on its properness. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

noncomputable def cohenNames : BinarySchema 5 := {
  code := closedₛ .existsE (.conj (check_m (.bound 4) (.bound 7) .newest)
    (cohen_names_m (.bound 6) (.bound 5) (.bound 6) .newest (.bound 3) (.bound 2) (.bound 1))) }

theorem cohen_spec (ρ : Env M 1) (B R b A T t) :
    names cohenNames ρ B R b A T t ↔ ∃ k, Check_d M b (ρ.bound 0) k ∧
      Cohen_names_d pairs B R B k A T t := by
  simp only [names, cohenNames, schema_eval, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, check_sat_l M Z.1, cohen_names_sat_l pairs Z.1]
  rfl

include Z in
theorem cohen_factor (ρ : Env M 1) : ProperFactor cohenNames ρ := by
  intro α B R b stage
  obtain_dep ⟨k, hk, nk, unique⟩ := zf_check_l M zf stage.base (ρ.bound 0)
  obtain_dep ⟨A, T, t, h, uniq⟩ := cohen_names_l stage.order zf nk
  have nz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) B (eq ▸ stage.base)
  refine ⟨A, T, t, (cohen_spec Z ρ B R b A T t).mpr ⟨k, hk, h⟩,
    h.1.1, h.1.2.1, h.1.2.2, h.2.2.2.1 b stage.base nz, h.2.2.2.2 b stage.base nz,
    cohen_names_proper_l stage.order Z nk h stage.base nz, ?_⟩
  intro A' T' t' other
  obtain_dep ⟨k', hk', h'⟩ := (cohen_spec Z ρ B R b A' T' t').mp other
  have eq := unique k' hk'
  subst k'
  exact uniq A' T' t' h'

theorem cohen_reading {ω γ cf} (hw : M.IsOmega ω) (hc : M.IsCofinality pairs cf γ)
    (large : M.mem ω cf) (ρ : Env M 1) (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ δ b F G D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor cohenNames) ρ δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Proper_d pairs ω D V D ∧
      Generic_d M D V D U ∧ Reads Z ω γ F G b D V U :=
  extension Z hw hc large (cohen_factor Z ρ) enum onto

end InfinitaryCombinatorics.CountableSupport
