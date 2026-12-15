import MillerSentence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

/-- The upstream internal recursive history with countable support. -/
noncomputable def millerHistory : BinarySchema 3 :=
  row_iteration_s (successor (Definable.nameSchema Miller.formula)) true

variable (M : Structure.{u}) in
set_predicate MillerHistory_d / millerHistory_m (ω b δ F K) in M :=
  ⟪binary_pred_anchor_l[millerHistory] (rowₛ[δ,b,ω], F, K, ω)⟫

theorem read_history {ω b δ F K} (h : MillerHistory_d M ω b δ F K) :
    Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula))
      (Definable.nilEnv ω) δ F K := by
  apply (row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _).mp
  have eq : (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)),
      fun _ => ω⟩ : Env M 3) = (row_op_env_l (Definable.nilEnv ω) ω b).push δ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [← eq]
  exact h

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MillerValuesForced_d / millerValuesForced_m () bound in M using I :=
  ⟪∀ ω κ γ P b δ F K D V, groundCH_sat_l(ω, κ, γ, P) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, K) →
    force_all_anchor_sat_l[⟨millerValues_m, millerValues_m_freeClosed⟩] (rowₛ[], D, V, D)⟫

variable (M : Structure.{u}) in
set_predicate MillerSplittingForced_d / millerSplittingForced_m () bound in M :=
  ⟪∀ ω X b δ F K i D V w x, Formula.satisfies_isOmega_iff(ω) → omegaSplit_sat_l(ω, X) →
    millerHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(i, D, F) → entry_sat_l(i, V, K) →
    check_sat_l(b, ω, w) → check_sat_l(b, X, x) →
    force_all_anchor_sat_l[⟨omegaSplit_m (.bound 1) .newest, omegaSplit_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[x,w], D, V, D)⟫

noncomputable def millerValuesForced : Sentence :=
  ⟨millerValuesForced_m, millerValuesForced_m_freeClosed⟩

noncomputable def millerSplittingForced : Sentence :=
  ⟨millerSplittingForced_m, millerSplittingForced_m_freeClosed⟩

end Values

end InfinitaryCombinatorics.CountableSupport
