import InfinitaryCombinatorics.InnerModel.InclusionSentence
import InfinitaryCombinatorics.InnerModel.PowerBound
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # The two lower bounds for cardinal powers

Binary functions inject the power set into the function space. The
actual ranges of all functions give a cofinal family, even when the
requested set is empty.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w d κ θ F P : M.Domain}

theoremₛ binaryLower (hw : M.IsOmega w) (wk : M.MemberSubset w κ)
    (pow : M.IsPowerSetOf P d) (space : M.IsFunctionSpace I F d κ) :
    M.CardinalLessOrEqual I P F := by
  obtain_dep ⟨z, zw⟩ := (hw.isLimitOrdinal K).2.1
  obtain_dep ⟨o, ow, zo⟩ := (hw.isLimitOrdinal K).2.2 z zw
  have ne : z ≠ o := fun e => KP.mem_irrefl_d K o (e ▸ zo)
  obtainₛ two, digits := ⟪{z, o}⟫ via Z
  have sub : M.MemberSubset two κ := by
    intro x m
    rcases (digits x).mp m with xz | xo
    · exact wk x (xz.symm ▸ zw)
    exact wk x (xo.symm ▸ ow)
  obtainₛ B, binary := ⟪d ⟶ two⟫ using I via Z
  obtain_dep ⟨_, bj⟩ := ZF.equinumerous_powerSet_functionSpace Z I pow digits ne binary
  obtain_dep ⟨_, idd⟩ := Structure.Equinumerous.refl Z I d
  obtainₛ _, inc := ⟪two ↪ κ⟫ using I via sub
  exact transLE C ⟨_, bj.1⟩ (ZF.exists_functionSpaceTransportInjection Z I binary space idd inc)

theoremₛ rangesLower (cd : M.IsCardinal I d) (dk : M.mem d κ)
    (space : M.IsFunctionSpace I F d κ) (minimum : MinimumBlocks I κ d θ) :
    M.CardinalLessOrEqual I θ F := by
  let φ : BinarySchema 0 := ⟨closedₛ Formula.isRange kpair_convention_l .newest (.bound 1)⟩
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have read f Y : φ.denote ρ f Y ↔ M.IsRangeOf I Y f :=
    readₛ Formula.satisfies_isRange_iff I ..
  obtainₛ Q, power := ⟪𝒫(κ)⟫ via Z
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := F) (Y := Q) (by
    intro f fm
    have row := (space f).mp fm
    obtainₛ Y, ran := ⟪ranₛ(f)⟫ via Z, row
    exact ⟨Y, (power Y).mpr (fun x m =>
      ((ran x).mp m).elim fun _ e => row.output_mem_of_pairMember e), (read f Y).mpr ran⟩)
  obtainₛ R, image := ⟪ranₛ(g)⟫ via Z, fn
  have co : CofinalBlocks I κ d R := by
    constructor
    · intro Y m
      obtain_dep ⟨f, fy⟩ := (image Y).mp m
      have row := (space f).mp (fn.input_mem_of_pairMember fy)
      exact ⟨(power Y).mp (fn.output_mem_of_pairMember fy),
        ZF.range_size_l I Z cd.1 (ZF.exists_inclusionInjection Z I (source := d)
          (fun _ h => h)) row ((read f Y).mp (pick f Y fy))⟩
    rintro D sub ⟨_, inj⟩
    obtain_dep ⟨f, row, back⟩ := ZF.injection_retract_l I Z inj sub dk
    obtain_dep ⟨Y, _, fy⟩ := fn.2.2 f ((space f).mpr row)
    refine ⟨Y, (image Y).mpr ⟨f, fy⟩, ?_⟩
    intro x m
    obtain_dep ⟨i, _, xi⟩ := inj.1.2.2 x m
    exact (((read f Y).mp (pick f Y fy)) x).mpr ⟨i, back x i xi⟩
  obtain_dep ⟨b, cb, eq⟩ := ZFC.cardinal_rep_l I C F
  obtain_dep ⟨_, bf⟩ := eq
  obtain_dep ⟨_, fb⟩ := (show M.Equinumerous I b F from ⟨_, bf⟩).symm Z I
  exact transLE C (minimum.2 R co)
    (transLE C (ZF.range_size_l I Z cb.1 ⟨_, fb.1⟩ fn image) ⟨_, bf.1⟩)

end InfinitaryCombinatorics.DoddJensen
