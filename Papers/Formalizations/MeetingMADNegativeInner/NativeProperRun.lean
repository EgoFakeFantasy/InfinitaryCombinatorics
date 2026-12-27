import Formalizations.MeetingMADNegativeInner.NativeProperReady
import Formalizations.MeetingMADNegativeInner.NativeIndexedRun

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketProperStep_d / packetProperStep_m (w A U K D S C R N J s i T Q) in M using I :=
  ⟪∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ E ∈ N, (∀ E', entry_sat_l(E',i,J) → Formula.satisfies_extensionalEq_iff_eq(E',E)) ∧
      packetReply_sat_l(w,A,U,K,D,S,C,R,s,j,T,E,Q)⟫

variable {w A U K D S C R top N J s p : M.Domain}

theoremₛ native_proper_run
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (ready : PacketReady pairs w A U K D S C R N)
    (inj : M.IsSetInjectionFromTo pairs J N w)
    (pn : M.mem p N) (pc : M.mem p C)
    (tree : BudgetTree_d pairs w A U K D S p s) :
    ∃ H, PacketFusionRows_d pairs w A U K D S s H ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p H) ∧
      (∀ i T, Entry_d M i T H → M.mem T N ∧ M.mem T C) ∧
      ∀ i j T Q, M.SuccessorOf j i → Entry_d M i T H → Entry_d M j Q H →
        ∃ E, M.mem E N ∧ (∀ E', Entry_d M E' i J → E'=E) ∧
          PacketReply_d pairs w A U K D S C R s j T E Q := by
  obtainₛ X,cut := ⟪T ∈ N | T ∈ C ∧ budgetTree_sat_l(w,A,U,K,D,S,T,s)⟫ using pairs
  obtainₛ W,prod := ⟪w × X⟫ using pairs
  obtainₛ V,pV := ⟪W × X⟫ using pairs
  obtainₛ F,law := ⟪v ∈ V | ∃ a Q i T, kpair_sat_l(v,a,Q) ∧
    kpair_sat_l(a,i,T) ∧ packetProperStep_sat_l(w,A,U,K,D,S,C,R,N,J,s,i,T,Q)⟫ using pairs
  have stepRead i T Q :
      PacketIndexedStep_d M F i T Q ↔ M.mem i w ∧ M.mem T X ∧ M.mem Q X ∧
        PacketProperStep_d pairs w A U K D S C R N J s i T Q := by
    constructor
    · rintro ⟨a,at',v,code,vF⟩
      obtain_dep ⟨vp,a',Q',i',T',code',at0,st⟩ := (law v).mp vF
      obtain ⟨ea,eQ⟩ := kpair_injective_l M code' code
      subst a'
      subst Q'
      obtain ⟨ei,eT⟩ := kpair_injective_l M at0 at'
      subst i'
      subst T'
      obtain_dep ⟨a',aw,Q',qx,code'⟩ := (pV v).mp vp
      obtain ⟨ea,eQ⟩ := kpair_injective_l M code' code
      subst a'
      subst Q'
      obtain_dep ⟨i',iw,T',tx,at0⟩ := (prod a).mp aw
      obtain ⟨ei,eT⟩ := kpair_injective_l M at0 at'
      subst i'
      subst T'
      exact ⟨iw,tx,qx,st⟩
    rintro ⟨iw,tx,qx,st⟩
    obtain_dep ⟨a,at0⟩ := pairs.total i T
    obtain_dep ⟨v,code⟩ := pairs.total a Q
    have aw := (prod a).mpr ⟨i,iw,T,tx,at0⟩
    have vp := (pV v).mpr ⟨a,aw,Q,qx,code⟩
    exact ⟨a,at0,v,code,(law v).mpr ⟨vp,a,Q,i,T,code,at0,st⟩⟩
  have px := (cut p).mpr ⟨pn,pc,tree⟩
  obtain_dep ⟨H,fn,init,step⟩ := native_indexed_run Z hw px (E := F) (by
    intro i hi T tx
    obtain ⟨tn,tc,bt⟩ := (cut T).mp tx
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨E,en,which⟩ : ∃ E, M.mem E N ∧ ∀ D, Entry_d M D i J → D=E := by
      by_cases has : ∃ E, Entry_d M E i J
      · obtain_dep ⟨E,ei⟩ := has
        exact ⟨E,inj.1.input_mem_of_pairMember ei,fun D di => inj.2 D E i di ei⟩
      exact ⟨p,pn,fun D di => (has ⟨D,di⟩).elim⟩
    obtain_dep ⟨Q,qn,reply⟩ := ready.refineTree s j T E (bt.1.1 s bt.2.1) hj tn en
      (native_reply_exists Z hw space free ram fnK pos bt hj)
    obtain_dep ⟨qc,L,hL,jL,B,stop,front⟩ := reply
    have qx := (cut Q).mpr ⟨qn,qc,front.1⟩
    exact ⟨Q,qx,(stepRead i T Q).mpr ⟨hi,tx,qx,j,hj,ij,E,en,which,qc,L,hL,jL,B,stop,front⟩⟩)
  have replies i j T Q (ij : M.SuccessorOf j i) (it : Entry_d M i T H) (jq : Entry_d M j Q H) :
      ∃ E, M.mem E N ∧ (∀ E', Entry_d M E' i J → E'=E) ∧
        PacketReply_d pairs w A U K D S C R s j T E Q := by
    obtain_dep ⟨_,_,_,j',hj',ij',E,en,which,reply⟩ := (stepRead i T Q).mp (step i j T Q ij it jq)
    have eq := ij'.eq Z.1 ij
    subst j'
    exact ⟨E,en,which,reply⟩
  refine ⟨H,⟨⟨X,fn⟩,fun i T it => ((cut T).mp (fn.output_mem_of_pairMember it)).2.2,?_⟩,
    init,fun i T it => ⟨((cut T).mp (fn.output_mem_of_pairMember it)).1,
      ((cut T).mp (fn.output_mem_of_pairMember it)).2.1⟩,replies⟩
  intro i j T Q ij it jq
  obtain_dep ⟨E,en,which,qc,L,hL,jL,B,stop,front⟩ := replies i j T Q ij it jq
  refine ⟨front.2.1,fun x xq sx l li fx => front.2.2.1 x xq sx l
    (jL l ((ij l).mpr (.inl li))) fx⟩

#print axioms native_proper_run
end Formalizations.MeetingMADNegativeInner


