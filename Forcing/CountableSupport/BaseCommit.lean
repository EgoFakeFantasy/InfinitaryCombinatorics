import BaseLive
import BaseRequests
import HullDecode
import BaseSplice

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A α B R b β C S γ D V H K J N p X k : M.Domain}

variable (M : Structure.{u}) in
set_predicate Commit_d / commit_m (C S V J X r) in M :=
  ⟪∀ s ∈ C, liveAt_sat_l(C, S, V, J, s, X, r)⟫

/-- Replace the projection by the continuation witness. The new
terminal condition is in N, remains active at the earlier cut and
carries the continuation at the next cut as a ground predicate. -/
theorem commit_move (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (link : Row_link_d pairs α B R D V) {U} (_gen : Generic_d M B R B U)
    (bg : M.mem β γ) (bn : M.mem β N) (closed : SpliceClosed M γ D N)
    (bits : Bits M ω D V H K) (table : Continuations Z ω A C S b D V H J)
    (hp : M.mem p D) (xa : M.mem X A) (move : HullMove Z ω A b B C S D V H N p X k U) :
    ∃ r, M.mem r N ∧ Active M B D V U r ∧ InitialBits_d M V H p X k r ∧ Commit_d M C S V J X r := by
  obtain_dep ⟨n, q, u, qn, un, hn, kn, hq, qp, hit, hu, bound, keep⟩ := move
  obtain_dep ⟨a, ac, rest⟩ := last.restrict q hq.1
  have ua := bound a ac (last.below q a hq.1 rest)
  obtain_dep ⟨r, rn, splice⟩ := closed β u q bg bn (last.mem u hu.1) un hq.1 qn
  obtain ⟨rd, rq, ru⟩ := last.splice q a u r hq.1 rest hu.1 ua splice
  have ur : M.IsRestrictionOf pairs u r β :=
    ⟨(last.rows u hu.1).graph, row_splice_prefix_l (last.rows u hu.1) splice⟩
  have active : Active M B D V U r := by
    refine ⟨rd, fun v hv rv => hu.2 v hv ?_⟩
    have vc := first.mem v hv
    have self : M.IsRestrictionOf pairs v v β := ⟨(last.rows v vc).graph,
      fun i s => ⟨fun iv => ⟨(last.rows v vc).domain i s iv, iv⟩, And.right⟩⟩
    exact last.mono r v u v rd (link.mem v hv) ur self rv
  refine ⟨r, rn, active, ⟨bits.trans r q p rd hq.1 hp rq qp, ?_⟩, fun s hs => ?_⟩
  · intro i hi ix
    exact (bits.down q r hq.1 rd rq i).1
      (hit i (((hw.isOrdinal kp).mem hn).transitive k kn i hi) ix)
  apply live_of_generics Z enum onto next table rd xa hu.1 ru hs
  intro G g _ gu kept
  exact possible_splice Z last bits g hq.1 gu splice rest ua (keep G g gu kept).2
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
