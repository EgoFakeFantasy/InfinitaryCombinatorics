import Formalizations.MeetingMADNegativeInner.NativeTraceNodeMap
import Formalizations.MeetingMADNegativeInner.NativeFinalRelativeConsistency

/-! A literal first-order no-tr(N)-MAD consequence of the fixed dyadic
countermodel: every MAD ideal reduces to the trace of the fair-coin null
ideal on the actual binary tree. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceNullReduction_d / traceNullReduction_m (w P D A h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,D,w) ∧
    ∀ X, Mad.idealSmall_sat_l(w,A,X) → ∃ Y,
      dyadicPreimage_sat_l(D,h,X,Y) ∧ traceNull_sat_l(w,P,D,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NoTraceNullMad_d / noTraceNullMad_m () bound in M using I :=
  ⟪∃ w P D, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    traceNodeSpace_sat_l(w,D) ∧ ∀ A, madFamily_sat_l(w,A) → ∃ h, traceNullReduction_sat_l(w,P,D,A,h)⟫

noncomputable def noTraceNullMadSentence : Sentence :=
  ⟨noTraceNullMad_m,noTraceNullMad_m_freeClosed⟩

variable {w P D W K J F A h : M.Domain}

theorem trace_null_reduction_of_dyadic
    (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (nodes : TraceNodeSpace_d M w D) (grid : DyadicGrid_d pairs w K W)
    (book : TraceDecodeBook_d pairs w K J)
    (bij : M.IsSetBijectionFromTo pairs F D W)
    (law : ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ TraceNodeMap_d M J p q)
    (red : DyadicReduction_d pairs w K W A h) :
    ∃ f, TraceNullReduction_d pairs w P D A f := by
  obtain_dep ⟨f,fn,comp⟩ := ZF.exists_compositionFunction zf pairs bij.1.1 red.1
  refine ⟨f,fn,?_⟩
  intro X hX
  obtain_dep ⟨Y,pre,small⟩ := red.2 X hX
  obtain_dep ⟨V,hV⟩ := dyadic_preimage_exists Z D F Y
  refine ⟨V,?_,trace_preimage_of_small Z hw power nodes grid book law hV small⟩
  intro p
  constructor
  · intro hp
    obtain_dep ⟨pd,q,qY,pq⟩ := (hV p).mp hp
    obtain_dep ⟨_,x,xX,qx⟩ := (pre q).mp qY
    exact ⟨pd,x,xX,(comp p x).mpr ⟨pd,q,pq,qx⟩⟩
  · rintro ⟨pd,x,xX,px⟩
    obtain_dep ⟨_,q,pq,qx⟩ := (comp p x).mp px
    exact (hV p).mpr ⟨pd,q,(pre q).mpr ⟨bij.1.1.output_mem_of_pairMember pq,x,xX,qx⟩,pq⟩

theorem no_trace_null_mad_sentence_iff : M.SatisfiesSentence noTraceNullMadSentence ↔
    ∃ w P D, M.IsOmega w ∧ M.IsPowerSetOf P w ∧ TraceNodeSpace_d M w D ∧
      ∀ A, MadFamily_d pairs w A → ∃ h, TraceNullReduction_d pairs w P D A h := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro H
    let f := fun _ : FreeVarId => Classical.choice M.nonempty
    exact (noTraceNullMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mp (H f)
  · intro H f
    exact (noTraceNullMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr H

include Z in
theorem fixed_dyadic_implies_no_trace_null_mad (h : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence noTraceNullMadSentence := by
  obtain ⟨w,K,W,hw,grid,all⟩ := (fixed_dyadic_sentence_iff Z).mp h
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨D,nodes⟩ := trace_node_space_exists Z hw power
  obtain_dep ⟨J,book⟩ := trace_decode_book Z hw grid
  obtain_dep ⟨F,bij,law⟩ := trace_decode_map_exists Z hw nodes grid book
  apply (no_trace_null_mad_sentence_iff Z).mpr
  refine ⟨w,P,D,hw,power,nodes,?_⟩
  intro A ha
  obtain ⟨h,red⟩ := all A ha
  exact trace_null_reduction_of_dyadic Z hw power nodes grid book bij law red

theorem no_trace_null_mad_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = noTraceNullMadSentence ∨ s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,hfixed,_,hno,_⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact joint_consistency_of_model C _ (fixed_dyadic_implies_no_trace_null_mad C hfixed) hno

#print axioms trace_null_reduction_of_dyadic
#print axioms fixed_dyadic_implies_no_trace_null_mad
#print axioms no_trace_null_mad_no_inner_measurable_consistency
end Formalizations.MeetingMADNegativeInner