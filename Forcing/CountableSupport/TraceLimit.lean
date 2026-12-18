import TraceThread
import ThreadFusion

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

variable {ω χ I κ H N W δ F T b γ D V α B R : M.Domain}

/-- The trace version of the proper iteration lemma at limits.
The cofinal sequence starts exactly at the prescribed left endpoint.
The support bound comes from the original hull N, independently of W. -/
theorem trace_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (outer : Hsub_d pairs ω κ H W)
    (sub : M.MemberSubset N W) (nw : M.mem N W)
    (fn : M.mem F N) (tn : M.mem T N) (wn : M.mem ω N)
    (rule : Row_rule_d pairs true ω φ ρ) (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (gn : M.mem γ N) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (closed : RefinesIn M D V N) (earlier : EarlierTrace Z F T b N W γ)
    (an : M.mem α N) (ag : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R T) :
    TraceInterval_d pairs α B R b D V N W := by
  intro m τ K trace quot name hit
  have sys := it.1
  have fin := sys.stages γ D V hd hv
  have dn := hull_lookup Z hull sys.conditions.2.1 fn gn hd
  have first := sys.links α γ B R D V hb hr hd hv (lim.1.transitive.memberSubset ag)
  have master := ordinary_master Z (refine_prefix Z first closed) sub trace
  obtain_dep ⟨E, sched, tasks, cover⟩ := trace_schedule Z outer nw (sub D dn) fin.order
  have run : ∀ γ₀ A x, M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀ →
      (∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ) →
      Entry_d M b α A → KPair_d M x m τ →
      ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x Q ∧
        (∀ i y, Entry_d M i y Q → Row_pr_thread_d pairs F T b D N A i y) ∧
        ∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
          Row_pr_advance_d pairs F T b D V N A E i y z := by
    intro γ₀ A x weak idx start code
    have init : TraceState_d pairs F T b D N A W b x :=
      ⟨α, B, R, m, τ, start, hb, hr, ⟨m, τ, K, code, master, name, quot, hit⟩, code, trace⟩
    exact trace_thread Z enum onto hull outer sub fn tn gn sys hd hv closed earlier weak idx
      sched tasks init
  obtain_dep ⟨q, hq, rest, low, _, hits⟩ :=
    fuse_schedule Z hull fn wn rule it lim gn hd hv an ag hb hr master name E run
  refine ⟨q, trace_of_generics enum onto fin.order hq ?_, rest, low⟩
  intro U gen gq L lw dense
  obtain_dep ⟨i, Y, hi, iy, yl⟩ := cover L lw dense
  obtain_dep ⟨Y', r, iy', gr, ry⟩ := hits U gen gq i hi
  have eq := sched.1.2 i Y Y' iy iy'
  subst Y'
  exact ⟨r, (tasks i Y iy).1 r ry, yl r ry, gr⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
