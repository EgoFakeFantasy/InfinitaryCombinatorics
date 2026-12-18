import TraceCompose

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
set_predicate TraceStage_d / traceStage_m (F T b N W γ) in M using I :=
  ⟪γ ∈ N → ∀ α B R D V, α ∈ N → α ⊆ γ →
    entry_sat_l(α, B, F) → entry_sat_l(α, R, T) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, T) →
      traceInterval_sat_l(α, B, R, b, D, V, N, W)⟫

variable {ω χ I κ H N W δ F T b γ D V : M.Domain}

def AdjacentTrace (F T b N W γ : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.MemberSubset β γ → M.SuccessorOf β α →
    Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      TraceInterval_d pairs α B R b C S N W

/-- Propagate the trace property at adjacent steps through all
internal intervals up to γ. The outer hull need not be the hull
used for the ordinary proper iteration lemma. -/
theorem trace_induction {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (outer : Hsub_d pairs ω κ H W)
    (sub : M.MemberSubset N W) (nw : M.mem N W)
    (fn : M.mem F N) (tn : M.mem T N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (closed : RefinesIn M D V N) (next : AdjacentTrace Z F T b N W γ) :
    TraceStage_d pairs F T b N W γ := by
  let η := (((((Definable.nilEnv b).push F).push T).push b).push N).push W
  let ψ : UnarySchema 5 := {
    code := closedₛ traceStage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : ψ.denote η i ↔ TraceStage_d pairs F T b N W i :=
    readₛ traceStage_sat_l pairs Z.1 (η.push i) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have sys := it.1
  apply interval_induction Z (fun B R => TraceMaster_d M B R N W) (fun _ _ _ h => h.1)
    hull sys hd ψ η law next
  intro i C S lim ni ig hc hs ih α B R an lt hb hr
  exact trace_limit Z enum onto hull outer sub nw fn tn wn rule it lim ni hc hs
    (refine_prefix Z (sys.links i γ C S D V hc hs hd hv ig) closed)
    (fun a P L j U Y na nj ji aj => ih j ji nj a P L U Y na aj) an lt hb hr

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
