import RequestDensity

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate Section_d / section_m (D H i W) in M :=
  ⟪∀ r, r ∈ W ↔ r ∈ D ∧ entry_sat_l(i, r, H)⟫

/-- Package any definable family of requests into the function E
read by the YesMetaZFC proper iteration thread. -/
theorem request_graph {n} (φ : BinarySchema n) (ρ : Env M n)
    (ω D : M.Domain) (requirement : M.Domain → M.Domain → Prop)
    (law : ∀ i r, φ.denote ρ i r ↔ requirement i r) :
    ∃ E W, M.IsSetFunctionFromTo pairs E ω W ∧
      ∀ i Y, Entry_d M i Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ requirement i r := by
  obtain_dep ⟨H, _, graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ D ω
  let η := ((Definable.nilEnv D).push D).push H
  let ψ : BinarySchema 2 := { code := closedₛ section_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i Y : ψ.denote η i Y ↔ Section_d M D H i Y :=
    readₛ section_sat_l M Z.1 ((η.push i).push Y) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf D
  obtain_dep ⟨E, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := ω) (Y := W) (by
    intro i _
    let θ : UnarySchema 2 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
    let ξ := ((Definable.nilEnv H).push H).push i
    obtain_dep ⟨Y, sep⟩ := ZF.separation_exists_d zf θ ξ D
    exact ⟨Y, (power Y).mpr (fun r hr => ((sep r).mp hr).1), (read i Y).mpr fun r =>
      (sep r).trans (and_congr Iff.rfl (readₛ entry_sat_l M Z.1 (ξ.push r)
        (.bound 1) .newest (.bound 2)))⟩)
  refine ⟨E, W, fn, fun i Y iy r => ((read i Y).mp (pick i Y iy) r).trans ?_⟩
  exact and_congr_right fun hr => (graph i r).trans
    ⟨fun h => (law i r).mp h.2.2, fun h => ⟨fn.input_mem_of_pairMember iy, hr, (law i r).mpr h⟩⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
