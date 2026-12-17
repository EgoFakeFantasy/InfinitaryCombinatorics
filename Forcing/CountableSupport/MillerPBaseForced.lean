import MillerAllBases
import MillerArbitraryGround

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MillerKeepsPBase_d / millerKeepsPBase_m () bound in M using I :=
  ⟪∀ ω A b δ F K i D V w a, Formula.satisfies_isOmega_iff(ω) → pBase_sat_l(ω, A) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(i, D, F) → entry_sat_l(i, V, K) →
    check_sat_l(b, ω, w) → check_sat_l(b, A, a) →
    force_all_anchor_sat_l[⟨pBase_m (.bound 1) .newest, pBase_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], D, V, D)⟫

noncomputable def millerKeepsPBase : Sentence := ⟨millerKeepsPBase_m, millerKeepsPBase_m_freeClosed⟩

/-- Every condition of every internal Miller row preserves a checked
P-point base. Use the existing countable-ground fusion only inside the
completeness argument, before applying soundness on arbitrary grounds. -/
theoremₛ derives_millerKeepsPBase : Derives ZFC millerKeepsPBase := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerKeepsPBase_sat_l (pairing z) z.1 η).mpr
  intro ω A b δ F K i D V w a hw fam history hd hv cw ca p hp nz
  have it := read_history z history
  have row := it.1.stages i D V hd hv
  have hzf := ZFC.models_zf_l z
  have nw := check_name_l G (check_range_l G hzf) row.base cw
  have na := check_name_l G (check_range_l G hzf) row.base ca
  apply forces_countable_l row.order hzf enum onto (pBase_m (.bound 1) .newest)
    (pBase_m_freeClosed _ _ rfl rfl) _ (Fin.cases na (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro U gen _ ξ val
  obtain_dep ⟨ez, e, chk, kept⟩ := Miller.pbase_all z enum onto hw it fam hd hv gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  apply (pBase_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change PBase_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ea]
  exact kept

/-- In any generic extension, with no external enumeration of the ground,
the checked embedding supplied by the caller preserves the family. -/
theoremₛ miller_preserves_pbase {ω A b δ F K i D V} {ρ : Env M 0}
    (hw : M.IsOmega ω) (fam : PBase_d pairs ω A)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K)
    {U} (gen : Generic_d M D V D U)
    (ez : (extension_l M zf D V D U).Models ZFC)
    (e : M.Domain → (extension_l M zf D V D U).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    PBase_d (pairing ez) (e ω) (e A) := by
  have st := it.1.stages i D V hd hv
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf st.base ω
  obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf st.base A
  have sat := FirstOrderSemantics.sound_l Z derives_millerKeepsPBase
  rw [Structure.satisfiesSentence_iff] at sat
  have force := (millerKeepsPBase_sat_l pairs Z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
    ω A b δ F K i D V w a hw fam (encode_history Z it) hd hv cw ca p hp.1 hp.2
  let N := extension_l M zf D V D U
  let η : Env N 2 := ((Definable.nilEnv (M := N) (e ω)).push (e ω)).push (e A)
  have val := (forcing_closed_truth_l zf st.order gen (pBase_m (.bound 1) .newest)
    (pBase_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons w Fin.elim0), fun _ => D⟩ : Env M 2) η
    (Fin.cases (chk A a ca) (Fin.cases (chk ω w cw) (fun j => Fin.elim0 j)))).mp ⟨p, gp, force⟩
  exact (pBase_sat_l (pairing ez) ez.1 η (.bound 1) .newest).mp val

end Values

end InfinitaryCombinatorics.CountableSupport
