import PrefixContinuum

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
variable {χ I κ P : M.Domain}

variable {δ F G w v : M.Domain}

/-- Use YesMetaZFC's lift for the very hull that selected the splitter.
No assumption on external well-foundedness of the ground model. -/
theorem lifted_trace (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (master : Mstr_d M B R B N m) (gm : U m)
    (lift : Hlift_d M ω δ F G b χ I N w v)
    (ad : M.mem α δ) (an : M.mem α N) (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (e : M.Domain → (later).Domain)
    (chk : ∀ x c, Check_d M b x c → Qval_d M B R B U c (e x)) :
    ∃ X Y, Hsub_d (pairing (preserves_zfc_l row.order Z gen)) (e ω) (e χ) X Y ∧
      ∀ x, (later).mem x Y ↔ Ng_mem_d M B R B U N x := by
  obtain_dep ⟨ν, nv⟩ := ng_name_exists_l M zf B I
  obtain_dep ⟨μ, nm⟩ := ng_name_exists_l M zf B N
  obtain_dep ⟨X, vx⟩ := name_value_l (R := R) (z := B) (U := U) nv.1
  obtain_dep ⟨Y, vy⟩ := name_value_l (R := R) (z := B) (U := U) nm.1
  have force := lift.2.2 α B R m ν μ ad an hb hr row.order row.base master
    (row.top m master.1) nv nm
  let η := hsub_env_l (M := later) (e ω) (e χ) X Y
  have sat := (forcing_closed_truth_l zf row.order gen hsub_body_m hsub_body_closed_l
    (hsub_env_l w v ν μ) η (Fin.cases vy (Fin.cases vx (Fin.cases
      (chk χ v lift.2.1) (fun _ => chk ω w lift.1))))).mp ⟨m, gm, force⟩
  have ez := preserves_zfc_l row.order Z gen
  exact ⟨X, Y, (hsub_sat_l (pairing ez) ez.1 η (.bound 3) (.bound 2) (.bound 1) .newest).mp sat,
    ng_value_l row.order zf gen nm vy⟩

/-- Recover the actual definition of a factor in the first extension. -/
theorem factor_in_prefix {θ : UnarySchema 2} {ρ : Env M 0}
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (gb : U b) (raw : names (Definable.nameSchema θ) ρ B R b A T t)
    {Q J : (later).Domain} (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    : ∃ s, Formula.satisfies ((((Definable.nilEnv (M := later) Q).push J).push Q).push s)
      θ.code.erase := by
  obtain_dep ⟨_, _, nt, _, _, _, _, _, force⟩ :=
    (Definable.decode Z θ ρ B R b A T t).mp raw
  obtain_dep ⟨s, vs⟩ := name_value_l (R := R) (z := B) (U := U) nt
  let η := (((Definable.nilEnv (M := later) Q).push J).push Q).push s
  have sat := (forcing_closed_truth_l zf row.order gen θ.code.erase
    θ.code.closed ((((Definable.nilEnv B).push T).push A).push t) η
    (Fin.cases vs (Fin.cases va (Fin.cases vt (fun i => Fin.elim0 i))))).mp
    ⟨b, gb, force b row.base (gen.proper b gb).2⟩
  exact ⟨s,sat⟩

theorem miller_in_prefix {ρ : Env M 0}
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (gb : U b) (raw : names (Definable.nameSchema Miller.formula) ρ B R b A T t)
    {Q J : (later).Domain} (va : Qval_d M B R B U A Q) (vt : Qval_d M B R B U T J)
    {o} (ho : (later).IsOmega o) :
    ∃ S, Miller.Poset_d (pairing (preserves_zfc_l row.order Z gen)) o Q J S := by
  obtain_dep ⟨s,sat⟩ := factor_in_prefix Z row gen gb raw va vt
  let η := (((Definable.nilEnv (M := later) Q).push J).push Q).push s
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨a, ha, pos⟩ := (Miller.formula_iff ez η).mp sat
  have eq := ez.1.eq_of_same_members a o (fun i => ⟨ha.2 _ ho.1 i, ho.2 _ ha.1 i⟩)
  subst a
  exact ⟨s, pos⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
