import BaseInvariant
import QuotientStep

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

variable {α B R b β C S D V N X J E E' y z : M.Domain}

theorem move_subset (hb : M.mem b B) (sub : M.MemberSubset E' E)
    (move : Row_pr_move_d pairs α B R b D V N β S E' y z) :
    Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m, τ, s, σ, K, ν, η, cy, cz, rest, name, quot, cv, ce, hit, mem, le, cut⟩ := move
  obtain_dep ⟨η', ce', _⟩ := zf_check_l M zf hb E
  refine ⟨m, τ, s, σ, K, ν, η', cy, cz, rest, name, quot, cv, ce', hit, ⟨mem.1, ?_⟩, le, cut⟩
  intro a ha
  obtain_dep ⟨r, t, v, hr, tv, rv, eq⟩ := mem.2 a ha
  obtain_dep ⟨vb, x, xe, cx⟩ := (check_entry_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) ce t v).mp tv
  exact ⟨r, t, v, hr, (check_entry_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) ce' t v).mpr
    ⟨vb, x, sub x xe, cx⟩, rv, eq⟩

include Z in
theorem commit_request (C S V J X E : M.Domain) :
    ∃ W, ∀ r, M.mem r W ↔ M.mem r E ∧ Commit_d M C S V J X r := by
  let η := (((((Definable.nilEnv C).push C).push S).push V).push J).push X
  let φ : UnarySchema 5 := {
    code := closedₛ commit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨W, cut⟩ := ZF.separation_exists_d zf φ η E
  exact ⟨W, fun r => (cut r).trans (and_congr Iff.rfl
    (readₛ commit_sat_l M Z.1 (η.push r) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
