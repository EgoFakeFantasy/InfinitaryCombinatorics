import TraceState
import RequestRecursion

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
  apply serial_thread Z hull.1 sys.empty η φ _ law _ init
  · rintro i j y hi ij ⟨α, B, R, m, τ, ia, hb, hr, st, key, good⟩
    obtain_dep ⟨l, il, hl⟩ := hull.1.1.2 i hi
    have same := Z.1.eq_of_same_members l j (fun t => (il t).trans (ij t).symm)
    have hj : M.mem j ω := same ▸ hl
    have f := cof.isSetFunctionFromTo
    obtain_dep ⟨β, bg, jb⟩ := f.2.2 j hj
    obtain ⟨an, _⟩ := idx i α ia
    obtain ⟨bn, lt⟩ := idx j β jb
    obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd lt
    obtain_dep ⟨Y, yw, iy⟩ := seq.2.2 i hi
    have ab : M.MemberSubset α β := by
      rcases cof.isNondecreasing.2 i hi j hj ij.predecessor_mem α β ia jb with eq | lt'
      · exact eq ▸ fun _ h => h
      exact (cof.1.1.mem bg).transitive.memberSubset lt'
    have first := sys.links α β B R C S hb hr hc hs ab
    have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
    have last := sys.links β γ C S D V hc hs hd hv (ord.transitive.memberSubset lt)
    obtain_dep ⟨z, s, σ, new, code, trace, mv⟩ := advance_trace_state Z enum onto hull outer sub an
      (hull_lookup Z hull sys.conditions.2.1 fn an hb) (hull_lookup Z hull sys.relations.2.1 tn an hr)
      (hull_lookup Z hull sys.conditions.2.1 fn gn hd) (hull_lookup Z hull sys.relations.2.1 tn gn hv)
      closed bn ab (sys.stages α B R hb hr) (sys.stages β C S hc hs) (sys.stages γ D V hd hv).order
      first last (earlier α B R β C S an bn lt ab hb hr hc hs) yw (tasks i Y iy) st key good
    exact ⟨z, ⟨β, C, S, s, σ, jb, hc, hs, new, code, trace⟩,
      j, α, B, R, β, C, S, Y, ij, ia, jb, hb, hr, hc, hs, iy, mv⟩
  rintro i y ⟨α, B, R, _, _, ia, hb, hr, st, _⟩
  exact ⟨α, B, R, ia, hb, hr, st⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
