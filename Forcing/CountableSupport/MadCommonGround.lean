import MadNamedMinimum

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

open Mad

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CommonMad_d / commonMad_m () bound in M using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω, κ, γ, P) →
    ∃ A b w k a, tightMad_sat_l(ω, A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A, κ) ∧
      check_sat_l(b, ω, w) ∧ check_sat_l(b, κ, k) ∧ check_sat_l(b, A, a) ∧
      (∃ δ F K D V, millerHistory_sat_l(ω, b, δ, F, K) ∧ entry_sat_l(γ, D, F) ∧
        entry_sat_l(γ, V, K) ∧ b ∈ D ∧
        force_all_anchor_sat_l[⟨minimumFamily_m (.bound 2) (.bound 1) .newest,
          minimumFamily_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[a,k,w], D, V, D) ∧
        force_all_anchor_sat_l[⟨millerMad_m, millerMad_m_freeClosed⟩] (rowₛ[], D, V, D)) ∧
      (∃ δ F K D V, mathiasHistory_sat_l(ω, b, δ, F, K) ∧ entry_sat_l(γ, D, F) ∧
        entry_sat_l(γ, V, K) ∧ b ∈ D ∧
        force_all_anchor_sat_l[⟨losesMad_m (.bound 1) .newest, losesMad_m_freeClosed _ _ rfl rfl⟩]
          (rowₛ[a,w], D, V, D) ∧
        force_all_anchor_sat_l[⟨mathiasMad_m, mathiasMad_m_freeClosed⟩] (rowₛ[], D, V, D))⟫

noncomputable def commonMad : Sentence := ⟨commonMad_m, commonMad_m_freeClosed⟩

private theorem mathias_history {ω b δ F K}
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Mathias.formula))
      (Definable.nilEnv ω) δ F K) : MathiasHistory_d M ω b δ F K := by
  have h := (row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _).mpr it
  have eq : (row_op_env_l (M := M) (Definable.nilEnv ω) ω b).push δ =
      (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)), fun _ => ω⟩ : Env M 3) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [eq] at h
  exact h

/-- One CH witness and one literal check name, chosen in the common
ground. The two forcing relations belong to two separate histories.
Both terminal rows exist; their value statements are not conjoined in
one extension. -/
theorem derives_commonMad : Derives ZFC commonMad := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (commonMad_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  have hz := ZFC.models_zf_l z
  obtain_dep ⟨A, fam, hit⟩ := one_hit_of_ch z ground.1 ground.2.1 ground.2.2.2.1 ground.2.2.2.2
  have tight : TightMad_d (pairing z) ω A := ⟨fam, tight_of_one_hit z ground.1 fam hit⟩
  have cap := chosen_cap z ground fam
  obtain_dep ⟨δ, b, F, K, D, V, _, mi, hd, hv⟩ := Miller.iteration z ground.1 ground.2.2.1.1
  obtain_dep ⟨δ', c, F', K', D', V', _, ma, hd', hv'⟩ := Mathias.iteration z ground.1 ground.2.2.1.1
  have same : c = b := z.1.eq_of_same_members c b fun x => iff_of_false (ma.1.empty x) (mi.1.empty x)
  subst c
  have top := (mi.1.stages γ D V hd hv).base
  obtain_dep ⟨w, cw, _⟩ := zf_check_l G hz top ω
  obtain_dep ⟨k, ck, _⟩ := zf_check_l G hz top κ
  obtain_dep ⟨a, ca, _⟩ := zf_check_l G hz top A
  have m := encode_history z mi
  have q := mathias_history z ma
  refine ⟨A, b, w, k, a, tight, cap, cw, ck, ca,
    ⟨δ, F, K, D, V, m, hd, hv, top, forced_minimum z enum onto ground tight cap mi hd hv cw ck ca, ?_⟩,
    ⟨δ', F', K', D', V', q, hd', hv', (ma.1.stages γ D' V' hd' hv').base, ?_, ?_⟩⟩
  · have sat := FirstOrderSemantics.sound_l z derives_millerMadForced
    rw [Structure.satisfiesSentence_iff] at sat
    exact (millerMadForced_sat_l (pairing z) z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
      ω κ γ P b δ F K D V ground m hd hv
  · have sat := FirstOrderSemantics.sound_l z derives_mathiasBreaksOld
    rw [Structure.satisfiesSentence_iff] at sat
    have lt := (successor_facts z ground.1 ground.2.1 ground.2.2.1).2.1
    exact (mathiasBreaksOld_sat_l (pairing z) z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
      ω b δ' F' K' γ D' V' ground.1 q ⟨κ, lt⟩ hd' hv' A w a fam cw ca
  · have sat := FirstOrderSemantics.sound_l z derives_mathiasMadForced
    rw [Structure.satisfiesSentence_iff] at sat
    exact ((mathiasMadForced_sat_l (pairing z) z.1 (Definable.nilEnv ω)).mp (sat (fun _ => ω))
      ω κ γ P b δ' F' K' D' V' ground q hd' hv').1

end Values

end InfinitaryCombinatorics.CountableSupport
