import Formalizations.MeetingMADNegativeInner.NativeTraceNullCost
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

/-! The actual domain 2^{<ω}, written with length-tagged support sets.
The dyadic grid is bijective to it by a single model-coded map. -/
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
set_predicate TraceNode_d / traceNode_m (w p) in M :=
  ⟪∃ i ∈ w, ∃ t, t ⊆ i ∧ kpair_sat_l(p,i,t)⟫

variable (M : Structure.{u}) in
set_predicate TraceNodeSpace_d / traceNodeSpace_m (w D) in M :=
  ⟪∀ p, p ∈ D ↔ traceNode_sat_l(w,p)⟫

variable (M : Structure.{u}) in
set_predicate TraceNodeMap_d / traceNodeMap_m (J p q) in M :=
  ⟪∃ i t g a, kpair_sat_l(p,i,t) ∧ kpair_sat_l(q,i,a) ∧
    entry_sat_l(i,g,J) ∧ entry_sat_l(t,a,g)⟫

variable (M : Structure.{u}) in
set_predicate TraceNodeHit_d / traceNodeHit_m (X i x) in M :=
  ⟪∃ p ∈ X, ∃ t, kpair_sat_l(p,i,t) ∧ t ⊆ i ∧ CantorMass.agree_sat_l(i,t,x)⟫

variable (M : Structure.{u}) in
set_predicate TraceNodeInf_d / traceNodeInf_m (w X x) in M :=
  ⟪∀ a ∈ w, ∃ i ∈ w, i ∉ a ∧ traceNodeHit_sat_l(X,i,x)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceNull_d / traceNull_m (w P D X) in M using I :=
  ⟪X ⊆ D ∧ ∃ B, (∀ x, x ∈ B ↔ x ∈ P ∧ traceNodeInf_sat_l(w,X,x)) ∧
    CantorMass.null_sat_l(w,P,B)⟫

variable {w P D W K J F X Y : M.Domain}

include Z in
theoremₛ trace_node_space_exists (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ D, TraceNodeSpace_d M w D := by
  obtain_dep ⟨V,prod⟩ := ZF.exists_cartesianProduct zf pairs w P
  obtainₛ D,law := ⟪p ∈ V | traceNode_sat_l(w,p)⟫
  refine ⟨D,fun p => (law p).trans ⟨And.right,?_⟩⟩
  rintro ⟨i,iw,t,ti,pair⟩
  exact ⟨(prod p).mpr ⟨i,iw,t,(power t).mpr (fun x hx =>
    (hw.isOrdinal kp).transitive i iw x (ti x hx)),pair⟩,i,iw,t,ti,pair⟩

theorem trace_decode_map_exists (_hw : M.IsOmega w) (nodes : TraceNodeSpace_d M w D)
    (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J) :
    ∃ F, M.IsSetBijectionFromTo pairs F D W ∧
      ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ TraceNodeMap_d M J p q := by
  obtainₛ F,fn,law := ⟪p ∈ D ↦ q ∈ W | traceNodeMap_sat_l(J,p,q)⟫ using pairs
  case total =>
    intro p pd
    obtain_dep ⟨i,iw,t,ti,pt⟩ := (nodes p).mp pd
    obtain_dep ⟨g,ig,⟨k,P',ik,pow,bij⟩,_⟩ := book i iw
    obtain_dep ⟨a,_,ta⟩ := bij.1.1.2.2 t ((pow t).mpr ti)
    obtain_dep ⟨q,qa⟩ := pairs.total i a
    exact ⟨q,i,t,g,a,pt,qa,ig,ta⟩
  case unique =>
    rintro p pd q q' ⟨i,t,g,a,pt,qa,ig,ta⟩ ⟨i',t',g',a',pt',qa',ig',ta'⟩
    obtain ⟨ei,et⟩ := kpair_injective_l M pt pt'
    subst i'
    subst t'
    obtain_dep ⟨j,jw,u,_,pu⟩ := (nodes p).mp pd
    have eq := (kpair_injective_l M pu pt).1
    subst j
    obtain_dep ⟨G,iG,⟨k,P',ik,pow,bij⟩,unique⟩ := book i jw
    have eg := unique g ig
    have eg' := unique g' ig'
    subst g
    subst g'
    have ea := bij.1.1.1.2 t a a' ta ta'
    subst a'
    exact kpair_unique_l M Z.1 qa qa'
  case bound =>
    rintro p q pd ⟨i,t,g,a,pt,qa,ig,ta⟩
    obtain_dep ⟨j,jw,u,_,pu⟩ := (nodes p).mp pd
    have eq := (kpair_injective_l M pu pt).1
    subst j
    obtain_dep ⟨G,iG,⟨k,P',ik,pow,bij⟩,unique⟩ := book i jw
    have eg := unique g ig
    subst g
    exact (grid.2.2 q).mpr ⟨i,jw,k,a,ik,bij.1.1.output_mem_of_pairMember ta,qa⟩
  refine ⟨F,⟨⟨fn,?_⟩,?_⟩,law⟩
  · intro p p' q pq p'q
    obtain_dep ⟨pd,i,t,g,a,pt,qa,ig,ta⟩ := (law p q).mp pq
    obtain_dep ⟨pd',i',t',g',a',pt',qa',ig',ta'⟩ := (law p' q).mp p'q
    obtain ⟨ei,ea⟩ := kpair_injective_l M qa qa'
    subst i'
    subst a'
    obtain_dep ⟨j,jw,u,_,pu⟩ := (nodes p).mp pd
    have eq := (kpair_injective_l M pu pt).1
    subst j
    obtain_dep ⟨G,iG,⟨k,P',ik,pow,bij⟩,unique⟩ := book i jw
    have eg := unique g ig
    have eg' := unique g' ig'
    subst g
    subst g'
    have et := bij.1.2 t t' a ta ta'
    subst t'
    exact kpair_unique_l M Z.1 pt pt'
  intro q qw
  obtain_dep ⟨i,iw,k,a,ik,ak,qa⟩ := (grid.2.2 q).mp qw
  obtain_dep ⟨g,ig,⟨k',P',ik',pow,bij⟩,_⟩ := book i iw
  have eq := grid.1.1.2 i k k' ik ik'
  subst k'
  obtain_dep ⟨t,tp,ta⟩ := bij.2 a ak
  obtain_dep ⟨p,pt⟩ := pairs.total i t
  have pd := (nodes p).mpr ⟨i,iw,t,(pow t).mp tp,pt⟩
  exact ⟨p,pd,(law p q).mpr ⟨pd,i,t,g,a,pt,qa,ig,ta⟩⟩

/-- The actual branch limsup of the preimage under the node map is
the exact same limsup as the dyadic-prefix code. -/
theorem trace_node_hit_iff {i x : M.Domain}
    (_hw : M.IsOmega w) (hi : M.mem i w)
    (nodes : TraceNodeSpace_d M w D) (_book : TraceDecodeBook_d pairs w K J)
    (law : ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ TraceNodeMap_d M J p q)
    (pre : DyadicPreimage_d M D F X Y) :
    TraceNodeHit_d M Y i x ↔ TraceHit_d M J X i x := by
  constructor
  · rintro ⟨p,py,t,pt,ti,tx⟩
    obtain_dep ⟨pd,q,qx,pq⟩ := (pre p).mp py
    obtain_dep ⟨_,j,u,g,a,pu,qa,jg,ua⟩ := (law p q).mp pq
    obtain ⟨ei,et⟩ := kpair_injective_l M pu pt
    subst j
    subst u
    exact ⟨t,g,a,q,ti,tx,jg,ua,qa,qx⟩
  · rintro ⟨t,g,a,q,ti,tx,ig,ta,qa,qx⟩
    obtain_dep ⟨p,pt⟩ := pairs.total i t
    have pd := (nodes p).mpr ⟨i,hi,t,ti,pt⟩
    have pq := (law p q).mpr ⟨pd,i,t,g,a,pt,qa,ig,ta⟩
    exact ⟨p,(pre p).mpr ⟨pd,q,qx,pq⟩,t,pt,ti,tx⟩

/-- The literal tagged binary-tree ideal is the fair-coin trace ideal,
and contains the preimage of any dyadic summable source set. -/
theorem trace_preimage_of_small
    (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (nodes : TraceNodeSpace_d M w D) (grid : DyadicGrid_d pairs w K W)
    (book : TraceDecodeBook_d pairs w K J)
    (law : ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ TraceNodeMap_d M J p q)
    (pre : DyadicPreimage_d M D F X Y) (small : DyadicSmall_d pairs w K W X) :
    TraceNull_d pairs w P D Y := by
  obtain_dep ⟨B,hB,null⟩ := dyadic_small_trace_null Z hw power grid book small
  refine ⟨fun p hp => ((pre p).mp hp).1,B,?_,null⟩
  intro x
  apply (hB x).trans
  apply and_congr Iff.rfl
  constructor <;> intro H a aw
  · obtain_dep ⟨i,iw,late,h⟩ := H a aw
    exact ⟨i,iw,late,(trace_node_hit_iff Z hw iw nodes book law pre).mpr h⟩
  obtain_dep ⟨i,iw,late,h⟩ := H a aw
  exact ⟨i,iw,late,(trace_node_hit_iff Z hw iw nodes book law pre).mp h⟩

#print axioms trace_node_space_exists
#print axioms trace_decode_map_exists
#print axioms trace_preimage_of_small
end Formalizations.MeetingMADNegativeInner