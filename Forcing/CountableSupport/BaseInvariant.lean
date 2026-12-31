import RequestRecursion
import BaseLive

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

variable (M : Structure.{u}) in
set_predicate BaseState_d / baseState_m (B R b V J p X y) in M :=
  ⟪∃ s τ W η, kpair_sat_l(y, s, τ) ∧
    (∀ r ∈ W, entry_sat_l(r, p, V) ∧ liveAt_sat_l(B, R, V, J, s, X, r)) ∧
    check_sat_l(b, W, η) ∧ mem_force_sat_l(B, R, B, s, τ, η)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BaseThread_d / baseThread_m (F T b D V N A L p X i y) in M using I :=
  ⟪∃ α B R J, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, T) ∧
    entry_sat_l(α, J, L) ∧ row_pr_state_sat_l(α, B, R, b, D, N, y) ∧
    baseState_sat_l(B, R, b, V, J, p, X, y)⟫

noncomputable def baseInvariant : BinarySchema (3+8) := {
  code := closedₛ baseThread_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest }

theorem base_invariant_law (F T b D V N A E L p X i y : M.Domain) :
    baseInvariant.denote (requestEnv ((((Definable.nilEnv b).push X).push p).push L)
      F T b D V N A E) i y ↔ BaseThread_d pairs F T b D V N A L p X i y := by
  let η := ((requestEnv ((((Definable.nilEnv b).push X).push p).push L)
    F T b D V N A E).push i).push y
  unfold baseInvariant
  simp only [schema_eval]
  exact baseThread_sat_l pairs Z.1 η
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
