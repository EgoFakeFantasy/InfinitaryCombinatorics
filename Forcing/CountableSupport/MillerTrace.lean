import MillerTraceSeed
import MillerAllBases

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω S R b δ F K γ D V B T : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Miller

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- Trace guides handle the two colors of every member of a new
sequence in one fusion. The zero row has a direct checked reading. -/
theorem omega_split_all_for {X} {θ : UnarySchema 2}
    (spec : Definable.Ordered.{u} θ) (proper : Definable.IsProper.{u} θ)
    (guide : RowQuotient.Guides.{u} θ) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K) (fam : OmegaSplit_d M ω X)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U := by
  by_cases h : ∃ i, M.mem i γ
  · have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
    have bg := ord.empty_mem_of_nonempty kp h it.1.empty
    obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z θ proper ρ)
    exact RowQuotient.split_of_lifted_trace Z enum onto hw fam rule pr it bg hd hv
      (RowQuotient.trace_seed_for Z spec guide enum onto hw it hd hv) gen
  exact checked_zero Z _ (omegaSplit_m (.bound 1) .newest)
    (fun N C η => omegaSplit_sat_l N C.1 η (.bound 1) .newest)
    (fun i hi => h ⟨i, hi⟩) (it.1.stages γ D V hd hv) gen fam

/-- Every ground ω-splitting family remains ω-splitting at every
internal length of a countable-support Miller iteration. Neither CH
nor a cofinality assumption on the endpoint is used. -/
theorem omega_split_all {X} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : iter) (fam : OmegaSplit_d M ω X)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U :=
  omega_split_all_for Z ordered presentation.projections RowQuotient.miller_guides enum onto hw it fam hd hv gen

end Miller

end InfinitaryCombinatorics.CountableSupport
