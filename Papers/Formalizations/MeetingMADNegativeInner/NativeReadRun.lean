import Formalizations.MeetingMADNegativeInner.NativeReadReply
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
variable {w A U K D S C R top H e E s p a : M.Domain}

theoremₛ native_read_run
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs w a)
    (addresses : M.IsSetFunctionFromTo pairs e S w)
    (vectors : NativeVectorFrontSource Z w A U K D S C R H E)
    (pc : M.mem p C)
    (tree : BudgetTree_d pairs w A U K D S p s) :
    ∃ F, PacketFusionRows_d pairs w A U K D S s F ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p F) ∧
      ∀ i j T Q, M.SuccessorOf j i → Entry_d M i T F → Entry_d M j Q F →
        PacketReadReply_d pairs w A U K D S C R H e E s i T Q := by
  obtainₛ X,cut := ⟪T ∈ C | budgetTree_sat_l(w,A,U,K,D,S,T,s)⟫ using pairs
  obtainₛ W,prod := ⟪w × X⟫ using pairs
  obtainₛ V,pV := ⟪W × X⟫ using pairs
  obtainₛ B,law := ⟪v ∈ V | ∃ b Q i T, kpair_sat_l(v,b,Q) ∧
    kpair_sat_l(b,i,T) ∧ packetReadReply_sat_l(w,A,U,K,D,S,C,R,H,e,E,s,i,T,Q)⟫ using pairs
  have stepRead i T Q :
      PacketIndexedStep_d M B i T Q ↔ M.mem i w ∧ M.mem T X ∧ M.mem Q X ∧
        PacketReadReply_d pairs w A U K D S C R H e E s i T Q := by
    constructor
    · rintro ⟨b,bt',v,code,vB⟩
      obtain_dep ⟨vp,b',Q',i',T',code',bt,st⟩ := (law v).mp vB
      obtain ⟨eb,eQ⟩ := kpair_injective_l M code' code
      subst b'
      subst Q'
      obtain ⟨ei,eT⟩ := kpair_injective_l M bt bt'
      subst i'
      subst T'
      obtain_dep ⟨b',bw,Q',qx,code'⟩ := (pV v).mp vp
      obtain ⟨eb,eQ⟩ := kpair_injective_l M code' code
      subst b'
      subst Q'
      obtain_dep ⟨i',iw,T',tx,bt⟩ := (prod b).mp bw
      obtain ⟨ei,eT⟩ := kpair_injective_l M bt bt'
      subst i'
      subst T'
      exact ⟨iw,tx,qx,st⟩
    rintro ⟨iw,tx,qx,st⟩
    obtain_dep ⟨b,bt⟩ := pairs.total i T
    obtain_dep ⟨v,code⟩ := pairs.total b Q
    have bw := (prod b).mpr ⟨i,iw,T,tx,bt⟩
    have vp := (pV v).mpr ⟨b,bw,Q,qx,code⟩
    exact ⟨b,bt,v,code,(law v).mpr ⟨vp,b,Q,i,T,code,bt,st⟩⟩
  have px := (cut p).mpr ⟨pc,tree⟩
  obtain_dep ⟨F,fn,init,step⟩ := native_indexed_run Z hw px (E := B) (by
    intro i hi T tx
    obtain ⟨tc,bt⟩ := (cut T).mp tx
    obtain_dep ⟨Q,reply⟩ := native_read_reply Z hw space free pos tab valid fa addresses vectors bt hi
    obtain_dep ⟨qc,j,hj,ij,L,hL,iL,when,B,stop,read⟩ := reply
    have qx := (cut Q).mpr ⟨qc,read.1.1⟩
    exact ⟨Q,qx,(stepRead i T Q).mpr ⟨hi,tx,qx,qc,j,hj,ij,L,hL,iL,when,B,stop,read⟩⟩)
  have reply i j T Q (ij : M.SuccessorOf j i) (it : Entry_d M i T F) (jq : Entry_d M j Q F) :
      PacketReadReply_d pairs w A U K D S C R H e E s i T Q :=
    ((stepRead i T Q).mp (step i j T Q ij it jq)).2.2.2
  refine ⟨F,⟨⟨X,fn⟩,fun i T it => ((cut T).mp (fn.output_mem_of_pairMember it)).2,?_⟩,
    init,reply⟩
  intro i j T Q ij it jq
  obtain_dep ⟨qc,j',hj',ij',L,hL,iL,when,B,stop,read⟩ := reply i j T Q ij it jq
  exact ⟨read.1.2.1,fun x xq sx l li fx => read.1.2.2.1 x xq sx l (iL l li) fx⟩

#print axioms native_read_run
end Formalizations.MeetingMADNegativeInner
