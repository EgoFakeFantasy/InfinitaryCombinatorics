import TraceState
import EnrichedThread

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

variable {ω χ I κ P N W δ F T b γ D V A E x₀ : M.Domain}

def EarlierTrace (F T b N W γ : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.mem β γ → M.MemberSubset α β →
    Entry_d M α B F → Entry_d M α R T → Entry_d M β C F → Entry_d M β S T →
      TraceInterval_d pairs α B R b C S N W

theorem trace_thread (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (outer : Hsub_d pairs ω κ P W)
    (sub : M.MemberSubset N W) (fn : M.mem F N) (tn : M.mem T N) (gn : M.mem γ N)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (closed : RefinesIn M D V N) (earlier : EarlierTrace Z F T b N W γ)
    {γ₀} (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ₀)
    (idx : ∀ i a, Entry_d M i a A → M.mem a N ∧ M.mem a γ)
    (seq : M.IsSetFunctionFromTo pairs E ω W)
    (tasks : ∀ i Y, Entry_d M i Y E → RequestIn_d M D V N Y)
    (init : TraceState_d pairs F T b D N A W b x₀) :
    ∃ X Q, M.IsSetFunctionFromTo pairs Q ω X ∧ Entry_d M b x₀ Q ∧
      (∀ i x, Entry_d M i x Q → Row_pr_thread_d pairs F T b D N A i x) ∧
      ∀ i j x y, M.SuccessorOf j i → Entry_d M i x Q → Entry_d M j y Q →
        Row_pr_advance_d pairs F T b D V N A E i x y := by
  let φ : BinarySchema (1+8) := {
    code := closedₛ traceState_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 7) (.bound 8) (.bound 10) (.bound 1) .newest }
  let η := (Definable.nilEnv b).push W
  have law i y : φ.denote (requestEnv η F T b D V N A E) i y ↔ TraceState_d pairs F T b D N A W i y :=
    readₛ traceState_sat_l pairs Z.1 (((requestEnv η F T b D V N A E).push i).push y)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 7) (.bound 8) (.bound 10) (.bound 1) .newest
  apply run_enriched Z hull.1 sys hd hv cof idx seq (fun B R => TraceMaster_d M B R N W) η φ law _ init
  intro i Y α B R β C S y m τ an bn lt ab hb hr hc hs first last iy st key good
  have yw := seq.output_mem_of_pairMember iy
  exact advance_trace_state Z enum onto hull outer sub an
      (hull_lookup Z hull sys.conditions.2.1 fn an hb) (hull_lookup Z hull sys.relations.2.1 tn an hr)
      (hull_lookup Z hull sys.conditions.2.1 fn gn hd) (hull_lookup Z hull sys.relations.2.1 tn gn hv)
      closed bn ab (sys.stages α B R hb hr) (sys.stages β C S hc hs) (sys.stages γ D V hd hv).order
      first last (earlier α B R β C S an bn lt ab hb hr hc hs) yw (tasks i Y iy) st key good
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
