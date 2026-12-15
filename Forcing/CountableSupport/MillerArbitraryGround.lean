import MillerDerivations

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

variable {ω X b δ F K i D V κ γ P : M.Domain} {ρ : Env M 0} {U : M.Domain → Prop}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K
local_alias "later" => extension_l M zf D V D U

theorem encode_history (it : iter) : MillerHistory_d M ω b δ F K := by
  have h := (row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _).mpr it
  have eq : (row_op_env_l ρ ω b).push δ =
      (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)), ρ.free⟩ : Env M 3) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [eq] at h
  exact h

/-- Soundness removes external countability from the preservation API.
The original family is interpreted by its check name. -/
theorem miller_preserves_splitting (hw : M.IsOmega ω) (it : iter) (fam : OmegaSplit_d M ω X)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U := by
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  have gb := gen.upward p b gp row.base (row.top p hp.1)
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨x, cx, _⟩ := zf_check_l M zf row.base X
  have sat := FirstOrderSemantics.sound_l Z derives_millerSplittingForced
  rw [Structure.satisfiesSentence_iff] at sat
  have force := (millerSplittingForced_sat_l M Z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
    ω X b δ F K i D V w x hw fam (encode_history Z it) hd hv cw cx p hp.1 hp.2
  obtain_dep ⟨e, chk, _, _⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  let η : Env (later) 2 := ((Definable.nilEnv (M := later) (e ω)).push (e ω)).push (e X)
  have val := (forcing_closed_truth_l zf row.order gen (omegaSplit_m (.bound 1) .newest)
    (omegaSplit_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0), fun _ => D⟩ : Env M 2) η
    (Fin.cases (chk X x cx) (Fin.cases (chk ω w cw) (fun j => Fin.elim0 j)))).mp ⟨p, gp, force⟩
  exact ⟨ez, e, chk, (omegaSplit_sat_l _ ez.1 η (.bound 1) .newest).mp val⟩

/-- The exact joint values in every indicated extension. No external
enumeration, well-foundedness or standardness hypothesis on M. -/
theorem miller_values (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    (later).Models (withSentence millerValues) := by
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  have sat := FirstOrderSemantics.sound_l Z derives_millerValuesForced
  rw [Structure.satisfiesSentence_iff] at sat
  have force := (millerValuesForced_sat_l pairs Z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
    ω κ γ P b δ F K D V ground (encode_history Z it) hd hv p hp.1 hp.2
  have ez := preserves_zfc_l row.order Z gen
  refine ⟨ez.1, fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (forcing_closed_truth_l zf row.order gen millerValues_m millerValues_m_freeClosed
    (Definable.nilEnv D) (⟨Fin.elim0, f⟩ : Env (later) 0) (fun j => Fin.elim0 j)).mp ⟨p, gp, force⟩

end Values

end InfinitaryCombinatorics.CountableSupport
