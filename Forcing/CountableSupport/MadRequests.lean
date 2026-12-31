import MadTraceOptions
import TraceSeed

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient Miller YesMetaZFC.SetTheory.Internal

variable {w A D V H K p N E J W : M.Domain}

/-- The decision table may be restricted to the hull without changing
any available hit. After gaining a point of X, exclude X itself on the
next refinement. This supplies the exact two-sided requests already
handled by the iteration's trace machinery. -/
theorem mad_requests (hw : M.IsOmega w) (hit : OneHit_d pairs w A)
    (bits : Bits M W D V H K) (pd : M.mem p D) (pn : M.mem p N)
    (rich : Rich Z w A D V H p) (cnt : M.CardinalLessOrEqual pairs N w)
    (en : M.MemberSubset E N)
    (lookup : ∀ j, M.mem j w → ∀ m, M.mem m w →
      ∃ Y, M.mem Y E ∧ ∀ r, M.mem r Y ↔ M.mem r D ∧ RowHit_d M H j m r)
    (closed : RefinesIn M D V N) (sch : Schedule M w J) :
    ∃ X, M.mem X A ∧ ∀ q, M.mem q D → M.mem q N → Entry_d M q p V →
      ∀ k, ∃ r, M.mem r D ∧ M.mem r N ∧ Entry_d M r q V ∧ SplitTask_d M w H V p X J k r := by
  obtain_dep ⟨X, xa, good⟩ := select_member Z hw hit rich cnt pd pn (bits.refl p pd)
  obtain_dep ⟨l, L, hl, xl, sub, size⟩ := avoid_one Z hw xa
  have reflect q (qd : M.mem q D) (qn : M.mem q N) j (hj : M.mem j w) m (hm : M.mem m w) (opts : ∃ r, M.mem r D ∧ Entry_d M r q V ∧ RowHit_d M H j m r) :
      ∃ r, M.mem r D ∧ M.mem r N ∧ Entry_d M r q V ∧ RowHit_d M H j m r := by
    obtain_dep ⟨Y, ye, rows⟩ := lookup j hj m hm
    obtain_dep ⟨r, rd, rq, yes⟩ := opts
    obtain_dep ⟨s, sn, sy, sq, _⟩ := closed Y q q (fun t h => ((rows t).mp h).1)
      (en Y ye) qd qn qd qn ⟨r, (rows r).mpr ⟨rd, yes⟩, rq, rq⟩
    exact ⟨s, ((rows s).mp sy).1, sn, sq, ((rows s).mp sy).2⟩
  refine ⟨X, xa, fun q qd qn qp k => ?_⟩
  by_cases used : ∃ j i, Index_d M J j i k
  · obtain_dep ⟨j, i, ji⟩ := used
    obtain ⟨hj, hi, unique⟩ := sch.2 j i k ji
    obtain_dep ⟨m, hm, im, mx, offer⟩ := good q qd qn qp j hj i hi
    obtain_dep ⟨r, rd, rn, rq, a, pair, ar⟩ := reflect q qd qn j hj m hm offer
    have rp := bits.trans r q p rd qd pd rq qp
    obtain_dep ⟨t, td, tr, n, hn, ni, yes, out⟩ := rich r rd rp j hj i hi l hl L sub size
    obtain_dep ⟨s, sd, sn, sr, hit'⟩ := reflect r rd rn j hj n hn ⟨t, td, tr, yes⟩
    refine ⟨s, sd, sn, bits.trans s r q sd rd qd sr rq,
      bits.trans s r p sd rd pd sr rp, fun x y xy => ?_⟩
    obtain ⟨rfl, rfl⟩ := unique x y xy
    exact ⟨⟨m, hm, im, mx, a, pair, (bits.down r s rd sd sr a).1 ar⟩,
      n, hn, ni, out X xl, hit'⟩
  exact ⟨q, qd, qn, bits.refl q qd, qp, fun j i ji => (used ⟨j, i, ji⟩).elim⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
