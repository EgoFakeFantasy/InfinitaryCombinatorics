import MathiasMad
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

/-- The actual upstream countable-support recursion for Mathias forcing. -/
noncomputable def mathiasHistory : BinarySchema 3 :=
  row_iteration_s (successor (Definable.nameSchema Mathias.formula)) true

variable (M : Structure.{u}) in
set_predicate MathiasHistory_d / mathiasHistory_m (ω b δ F K) in M :=
  ⟪binary_pred_anchor_l[mathiasHistory] (rowₛ[δ,b,ω], F, K, ω)⟫

theorem read_mathias_history {ω b δ F K} (h : MathiasHistory_d M ω b δ F K) :
    Row_iteration_d pairs true ω b (successor (Definable.nameSchema Mathias.formula))
      (Definable.nilEnv ω) δ F K := by
  apply (row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _).mp
  have eq : (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)),
      fun _ => ω⟩ : Env M 3) = (row_op_env_l (Definable.nilEnv ω) ω b).push δ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [← eq]
  exact h

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MathiasMadForced_d / mathiasMadForced_m () bound in M using I :=
  ⟪∀ ω κ γ P b δ F K D V, groundCH_sat_l(ω, κ, γ, P) →
    mathiasHistory_sat_l(ω, b, δ, F, K) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, K) →
    force_all_anchor_sat_l[⟨mathiasMad_m, mathiasMad_m_freeClosed⟩] (rowₛ[], D, V, D) ∧
    ∀ A w a, madFamily_sat_l(ω, A) → check_sat_l(b, ω, w) → check_sat_l(b, A, a) →
      force_all_anchor_sat_l[⟨losesMad_m (.bound 1) .newest, losesMad_m_freeClosed _ _ rfl rfl⟩]
        (rowₛ[a,w], D, V, D)⟫

noncomputable def mathiasMadForced : Sentence := ⟨mathiasMadForced_m, mathiasMadForced_m_freeClosed⟩

/-- Under CH every condition at the ground ℵ₂ row forces the six values
and, for each ground MAD, an infinite subset of ω almost disjoint from
all its checked members. Countable grounds are used only in the proof
of this closed Project sentence. -/
theorem derives_mathiasMadForced : Derives ZFC mathiasMadForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (mathiasMadForced_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P b δ F K D V ground history hd hv
  have it := read_mathias_history z history
  have row := it.1.stages γ D V hd hv
  have hzf := ZFC.models_zf_l z
  constructor
  · intro p hp nz
    apply forces_countable_l row.order hzf enum onto mathiasMad_m
      mathiasMad_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
    intro U gen _ ξ _
    exact (mathias_mad_generic z ground it hd hv gen).1 ξ
  intro A w a mad cw ca p hp nz
  have nw := check_name_l G (check_range_l G hzf) row.base cw
  have na := check_name_l G (check_range_l G hzf) row.base ca
  apply forces_countable_l row.order hzf enum onto (losesMad_m (.bound 1) .newest)
    (losesMad_m_freeClosed _ _ rfl rfl) _ (Fin.cases na (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro U gen _ ξ val
  obtain_dep ⟨e, chk, all⟩ := (mathias_mad_generic z ground it hd hv gen).2
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  apply (losesMad_sat_l _ ξ (.bound 1) .newest).mpr
  change LosesMad_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ea]
  exact all A mad

end Values

end InfinitaryCombinatorics.CountableSupport
