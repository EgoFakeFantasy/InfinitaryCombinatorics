import Formalizations.UniversalNull.Forcing

/-! Reduce the terminal tests inside the extension. A chart applied to the
whole Cantor space supplies a guard. The final tags can be assigned after
proving the small trace property. They need not code forcing names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "card" => M.CardinalLessOrEqual pairs

variable {w P a k c : M.Domain}

theoremₛ guard_of_sample (sc : M.IsCardinalSuccessor pairs c k)
    (hc : M.IsCardinalOf pairs c P) (sample : Sample_d pairs w P k) :
    Guard_d pairs w P k := by
  obtain_dep ⟨_,bij⟩ := hc.2
  have large : ¬ card P k := fun le =>
    ZF.cardinal_not_le_member_l pairs zf sc.1 sc.2.1
      (CantorMass.trans Z ⟨_,bij.1⟩ le)
  obtain_dep ⟨Y,D,f,_,size,ch,j,hj,hit⟩ := sample P (fun _ h => h) large
  obtain_dep ⟨A,pre⟩ := pre_exists Z D f Y
  refine ⟨A,fun x hx => ch.1.1 x ((pre x).mp hx).1,
    CantorMass.trans Z (pre_size Z ch.2.2.1 pre) size,j,hj,?_⟩
  intro O op light
  obtain_dep ⟨x,hx,out,found⟩ := hit O op light
  exact ⟨x,(pre x).mpr ⟨hx,found⟩,out⟩

/-- Any enumeration works. The preimage of a strict upper bound on the
cut has size at most k, even when the cut itself is included. -/
theoremₛ cut_of_trace (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (sc : M.IsCardinalSuccessor pairs c k) (hc : M.IsCardinalOf pairs c P)
    (trace : Trace_d pairs w P a k) : Cut_d pairs w P a c := by
  obtain_dep ⟨r,bij⟩ := hc.2.symm zf pairs
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    (show M.IsInfiniteCardinal pairs w c from
      ⟨sc.1,CantorMass.trans Z inf.2 (CantorMass.inc Z (sc.1.1.transitive.memberSubset sc.2.1))⟩)
  refine ⟨r,bij.1.1,?_⟩
  intro F size small t ht
  obtain_dep ⟨s,hs,ts⟩ := lim.2.2 t ht
  obtain_dep ⟨A,pre⟩ := pre_exists Z P r s
  obtainₛ N,cut := ⟪x ∈ A | ∃ X ∈ F, x ∈ X⟫
  have bound := CantorMass.trans Z (pre_size Z bij.1 pre) (ZF.cardinal_succ_bound_l pairs zf sc hs)
  refine ⟨N,trace F size small N (fun x hx => ((cut x).mp hx).2)
    (CantorMass.trans Z (CantorMass.inc Z fun x hx => ((cut x).mp hx).1) bound),?_⟩
  intro X hX x hx i xi low
  have hi := bij.1.1.output_mem_of_pairMember xi
  have lt : M.mem i s := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) (lim.1.mem hi) (lim.1.mem ht) with e | it | ti
    · exact e.symm ▸ ts
    · exact (lim.1.mem hs).transitive t ts i it
    · exact (low ti).elim
  exact (cut x).mpr ⟨(pre x).mpr ⟨(small X hX).1 x hx,i,lt,xi⟩,X,hX,hx⟩

theoremₛ cut_iff_trace (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (sc : M.IsCardinalSuccessor pairs c k) (hc : M.IsCardinalOf pairs c P) :
    BorelCut_d pairs w P a c ↔ Trace_d pairs w P a k := by
  refine ⟨fun h => trace_of_cuts Z hw inf sc (remove_borel_restriction Z h),fun h => ?_⟩
  obtain_dep ⟨r,fn,cut⟩ := cut_of_trace Z hw inf sc hc h
  exact ⟨r,fn,fun F size small => cut F size fun X hx => (small X hx).2⟩

variable (J : kpair_convention_l.Interpretation M) in
set_predicate FinalTests_d / finalTests_m () bound in M using J :=
  ⟪∃ w P a k c, window_sat_l(w,P,a,k,c) ∧ trace_sat_l(w,P,a,k) ∧
    sample_sat_l(w,P,k) ∧ escape_sat_l(w,a) ∧ belowDom_sat_l(w,k)⟫

theoremₛ final_tests_iff : FinalTests_d pairs ↔ Configuration_d pairs := by
  have equiv w P a k c (base : Window_d pairs w P a k c) :
      BorelCut_d pairs w P a c ↔ Trace_d pairs w P a k := by
    obtain ⟨hw,_,sa,sk,sc,cont⟩ := base
    exact cut_iff_trace Z hw
      ⟨sk.1,CantorMass.trans Z (CantorMass.inc Z (sa.1.1.transitive.memberSubset sa.2.1))
        (CantorMass.inc Z (sk.1.1.transitive.memberSubset sk.2.1))⟩ sc cont
  constructor
  · rintro ⟨w,P,a,k,c,win,tr,sample,esc,dom⟩
    exact ⟨w,P,a,k,c,win,(equiv w P a k c win).mpr tr,sample,
      guard_of_sample Z win.2.2.2.2.1 win.2.2.2.2.2 sample,esc,dom⟩
  · rintro ⟨w,P,a,k,c,win,cut,sample,_,esc,dom⟩
    exact ⟨w,P,a,k,c,win,(equiv w P a k c win).mp cut,sample,esc,dom⟩

def finalTests : Sentence := ⟨finalTests_m,finalTests_m_freeClosed⟩

def finalTestStep : Sentence :=
  ⟨forcingStep_m finalTests configuration,forcingStep_m_freeClosed _ _⟩

/-- The original tests hold over the same order with the original
quantifiers. In particular the choice of the new tags is internal. -/
theoremₛ derives_finalTestStep : Derives ZFC finalTestStep := by
  apply lift_calculation finalTests configuration
  intro N z η h
  exact (configuration_sat_l (pairing z) z.1 η).mpr
    ((final_tests_iff z).mp ((finalTests_sat_l (pairing z) z.1 η).mp h))

theoremₛ witness_of_final_tests {G : Structure.{0}} (z : G.Models ZFC)
    (h : Witness_d (M := G) finalTests) : Witness_d (M := G) configuration := by
  obtain_dep ⟨D,V,b,ord,hb,force⟩ := h
  have sat := FirstOrderSemantics.sound_l z derives_finalTestStep
  rw [Structure.satisfiesSentence_iff] at sat
  exact ⟨D,V,b,ord,hb,(forcingStep_sat_l z.1 finalTests configuration
    (Definable.nilEnv D)).mp (sat (fun _ => D)) D V ord force⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull
