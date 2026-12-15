import TraceSchedule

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceInterval_d / traceInterval_m (α B R b D V N W) in M using I :=
  ⟪∀ p τ K, traceMaster_sat_l(B, R, N, W, p) → row_quot_sat_l(α, B, b, D, N, K) →
    name_sat_l(B, τ) → mem_force_sat_l(B, R, B, p, τ, K) →
    ∃ q, traceMaster_sat_l(D, V, N, W, q) ∧ Formula.satisfies_isRestriction_iff(p, q, α) ∧
      row_quot_lower_sat_l(α, B, R, b, D, V, N, τ, p, q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceState_d / traceState_m (F T b D N A W i y) in M using I :=
  ⟪∃ α B R m τ, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, T) ∧
    row_pr_state_sat_l(α, B, R, b, D, N, y) ∧ kpair_sat_l(y, m, τ) ∧ traceMaster_sat_l(B, R, N, W, m)⟫

variable {ω χ I κ P N W α B R β C S b D V E m τ y : M.Domain}

theorem advance_trace_state (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (outer : Hsub_d pairs ω κ P W)
    (sub : M.MemberSubset N W) (an : M.mem α N) (bn : M.mem B N) (rn : M.mem R N)
    (dn : M.mem D N) (vn : M.mem V N) (closed : RefinesIn M D V N)
    (nextN : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (interval : TraceInterval_d pairs α B R b C S N W)
    (ew : M.mem E W) (req : RequestIn_d M D V N E)
    (state : Row_pr_state_d pairs α B R b D N y)
    (key : KPair_d M y m τ) (good : TraceMaster_d M B R N W m) :
    ∃ z s σ, Row_pr_state_d pairs β C S b D N z ∧ KPair_d M z s σ ∧ TraceMaster_d M C S N W s ∧
      Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m', τ', Q, code, master, name, quot, hit⟩ := state
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M key code
  have cut : TraceCut_d M N E D E := fun x =>
    ⟨fun h => ⟨req.1 x h, h, req.2.1 x h⟩, fun h => h.2.1⟩
  obtain_dep ⟨z, s, σ, _, st, mv, pair, trace, _⟩ :=
    advance_quotient Z enum onto hull nextN ab row next.order O first last key master quot name hit
      (E := E) (fun U gen gm q qn hq _ =>
        trace_quotient Z hull outer sub an bn rn dn vn closed row O (row_link_comp_l zf O ab first last)
          gen gm good ew cut req.2.2 qn hq)
      (TraceMaster_d M C S N W) (by
        intro ρ K quot' name' hit'
        obtain_dep ⟨s, trace, rest, low⟩ := interval m ρ K good quot' name' hit'
        exact ⟨s, trace.1, rest, ordinary_master Z (refine_prefix Z last closed) sub trace, low, trace⟩)
  exact ⟨z, s, σ, st, pair, trace, mv⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
