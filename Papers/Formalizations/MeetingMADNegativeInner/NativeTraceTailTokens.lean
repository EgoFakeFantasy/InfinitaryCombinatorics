import Formalizations.MeetingMADNegativeInner.NativeTraceNullBase
import Formalizations.MeetingMADNegativeInner.NativeDyadicTail

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate TraceClip_d / traceClip_m (a X V) in M :=
  ⟪∀ p, p ∈ V ↔ p ∈ X ∧ ¬prefixToken_sat_l(a,p)⟫

variable {w K W X Y a V i r R : M.Domain}

include Z in
theoremₛ trace_clip_exists (a X : M.Domain) : ∃ V, TraceClip_d M a X V := by
  obtainₛ V,law := ⟪p ∈ X | ¬prefixToken_sat_l(a,p)⟫
  exact ⟨V,law⟩

theorem trace_clip_pair (clip : TraceClip_d M a X V) {p b : M.Domain}
    (key : KPair_d M p i b) : M.mem p V ↔ M.mem p X ∧ ¬M.mem i a := by
  have pref : PrefixToken_d M a p ↔ M.mem i a := by
    constructor
    · rintro ⟨j,ja,q,qpair⟩
      exact (kpair_injective_l M qpair key).1 ▸ ja
    · intro ia
      exact ⟨i,ia,b,key⟩
  exact (clip p).trans (and_congr Iff.rfl (not_congr pref))

theorem trace_clip_section (clip : TraceClip_d M a X V)
    (notEarly : ¬M.mem i a) : DyadicSection_d M X w i R →
    DyadicSection_d M V w i R := by
  intro law b
  exact (law b).trans ⟨fun ⟨bw,p,px,key⟩ => ⟨bw,p,(trace_clip_pair clip key).mpr ⟨px,notEarly⟩,key⟩,
    fun ⟨bw,p,pv,key⟩ => ⟨bw,p,((clip p).mp pv).1,key⟩⟩

theorem trace_clip_empty_section (clip : TraceClip_d M a X V)
    (early : M.mem i a) {o} (empty : ∀ x, ¬M.mem x o) :
    DyadicSection_d M V w i o := by
  intro b
  exact ⟨fun h => (empty b h).elim,fun ⟨_,p,pv,key⟩ =>
    (((trace_clip_pair clip key).mp pv).2 early).elim⟩

include Z in
/-- The exact tail-token formula for a clipped rank grid. -/
theorem trace_rank_clip_code {f n T : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (grid : ∀ p, M.mem p Y ↔ DyadicGridPoint_d M w f p)
    (clip : TraceClip_d M a Y V) (tail : DyadicTailCode_d M f a n T) :
    SourceMass_d M V n T := by
  intro p
  constructor
  · intro hp
    obtain_dep ⟨⟨i,hi,r,b,B,q,ir,br,bn,bl,bq,iq⟩,late⟩ := (tail p).mp hp
    obtain_dep ⟨s,sa⟩ := pairs.total i b
    have sw := (grid s).mpr ⟨i,(hw.isOrdinal kp).transitive n hn i hi,r,b,ir,br,sa⟩
    have il : ¬M.mem i a := fun h => late ⟨i,h,q,iq⟩
    exact ⟨i,hi,b,B,q,⟨s,(trace_clip_pair clip sa).mpr ⟨sw,il⟩,sa⟩,bn,bl,bq,iq⟩
  · rintro ⟨i,hi,b,B,q,⟨s,sv,sa⟩,bn,bl,bq,iq⟩
    obtain ⟨sw,il⟩ := (trace_clip_pair clip sa).mp sv
    obtain_dep ⟨j,jw,r,c,jr,cr,sj⟩ := (grid s).mp sw
    obtain ⟨ei,eb⟩ := kpair_injective_l M sj sa
    subst j
    subst c
    exact (tail p).mpr ⟨⟨i,hi,r,b,B,q,jr,cr,bn,bl,bq,iq⟩,
      fun ⟨j,ja,v,jv⟩ => il ((kpair_injective_l M jv iq).1 ▸ ja)⟩

/-- Every dyadic-small set has actual finite tail numerators as small
as desired. The rowwise transfer retains the exact original index and
upper bits; no absolute convergence premise for a new branch is used. -/
theorem trace_small_tail_tokens {j : M.Domain} (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W) (small : DyadicSmall_d pairs w K W X)
    (hj : M.mem j w) :
    ∃ a, M.mem a w ∧ ∃ X', TraceClip_d M a X X' ∧
      ∀ n, M.mem n w → M.MemberSubset a n → ∃ T P Jp H,
        SourceMass_d M X' n T ∧ M.IsPowerSetOf P n ∧ M.IsPowerSetOf Jp j ∧
        M.IsCartesianProduct pairs H Jp T ∧ M.CardinalLessOrEqual pairs H P := by
  obtain_dep ⟨sub,f,bud,fn,bound⟩ := small
  obtain_dep ⟨a,aw,tail⟩ := dyadic_tail_small Z hw bud hj
  obtain_dep ⟨Y,ygrid⟩ := rank_grid_exists Z w hw fn
  obtain_dep ⟨X',xc⟩ := trace_clip_exists Z a X
  obtain_dep ⟨Y',yc⟩ := trace_clip_exists Z a Y
  have avail : ∀ i, M.mem i w → ∃ g, DyadicRowInject_d pairs w X' Y' i g := by
    intro i iw
    by_cases early : M.mem i a
    · obtain_dep ⟨o,empty,_⟩ := hw.1.1
      obtain_dep ⟨g,inj⟩ := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset o o from fun _ h => h)
      exact ⟨g,o,o,trace_clip_empty_section xc early empty,trace_clip_empty_section yc early empty,inj⟩
    obtain_dep ⟨k,_,ik⟩ := grid.1.2.2 i iw
    obtain_dep ⟨r,_,ir⟩ := fn.2.2 i iw
    obtain_dep ⟨R,hR,g,inj⟩ := bound i k r ik ir
    have sec := (source_section_unclipped Z hw grid.1 grid.2.2 sub ik).mp hR
    exact ⟨g,R,r,trace_clip_section xc early sec,
      trace_clip_section yc early (rank_grid_section Z w hw fn ygrid ir),inj⟩
  have point : ∀ p, M.mem p X' → ∃ i b, M.mem i w ∧ M.mem b w ∧ KPair_d M p i b :=
    fun p hp => dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p ((xc p).mp hp).1)
  refine ⟨a,aw,X',xc,?_⟩
  intro n nw an
  obtain_dep ⟨R,P,Jp,H,hr,pow,jpow,prod,le⟩ := tail n nw an
  obtain_dep ⟨T,ht⟩ := source_mass_exists Z w hw nw point
  have red := source_mass_transport Z w hw nw point avail ht (trace_rank_clip_code Z hw nw ygrid yc hr)
  obtain_dep ⟨G,pG⟩ := ZF.exists_cartesianProduct zf pairs Jp T
  exact ⟨T,P,Jp,G,ht,pow,jpow,pG,
    CantorMass.trans Z (CantorMass.product Z pG prod (CantorMass.refl Z Jp) red) le⟩

#print axioms trace_clip_exists
#print axioms trace_rank_clip_code
#print axioms trace_small_tail_tokens
end Formalizations.MeetingMADNegativeInner