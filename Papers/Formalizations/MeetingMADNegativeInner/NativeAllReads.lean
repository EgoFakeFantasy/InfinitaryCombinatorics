import Formalizations.MeetingMADNegativeInner.NativeReadRun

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

theoremₛ native_all_node_reads
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs w a)
    (addresses : M.IsSetFunctionFromTo pairs e S w)
    (vectors : NativeVectorFrontSource Z w A U K D S C R H E)
    (pc : M.mem p C)
    (tree : BudgetTree_d pairs w A U K D S p s) :
    ∃ Q, M.mem Q C ∧ BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q p ∧
      AllNodeReads_d M w C R H Q s e := by
  obtain_dep ⟨F,run,init,replies⟩ := native_read_run Z hw space free pos tab valid fa addresses vectors pc tree
  obtain_dep ⟨Q,cut,qt,sub⟩ := native_budget_fusion Z hw space fnK run (by
    intro i j T V ij it jv
    obtain_dep ⟨vc,j',hj',ij',L,hL,iL,when,B,stop,read⟩ := replies i j T V ij it jv
    have eq := ij'.eq Z.1 ij
    subst j'
    exact ⟨B,L,hL,iL,read.1,fun Y u l yB bt hl fu => native_stop_receipt Z hw space fnK free stop yB bt hl fu⟩)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have qp := sub o p (init o empty)
  have qc := (pos.2.1 Q).mpr ⟨qt.1.1,s,qt⟩
  refine ⟨Q,qc,qt,qp,?_⟩
  intro x xq sx n hn xn
  obtain_dep ⟨i,hi,fx⟩ := (space x).mp (qt.1.1 x xq)
  obtain_dep ⟨k,hk,fs⟩ := (space s).mp (qt.1.1 s qt.2.1)
  have ki := native_domain_subset Z fs fx sx
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨P,fn⟩ := run.1
  obtain_dep ⟨T,_,it⟩ := fn.2.2 i hi
  obtain_dep ⟨V,_,jv⟩ := fn.2.2 j hj
  obtain_dep ⟨vc,j',hj',ij',L,hL,iL,when,B,stop,read⟩ := replies i j T V ij it jv
  have eq := when k fs ki
  subst L
  have xV := sub j V jv x xq
  obtain_dep ⟨Y,yc,xy,nr,cover⟩ := read.2 x xV sx fx
  obtain_dep ⟨Z',zt,zq,cone⟩ := packet_cone_above Z hw space qt xq sx
  have zc := (pos.2.1 Z').mpr ⟨zt.1.1,x,zt⟩
  have zy : M.MemberSubset Z' Y := by
    intro u uz
    obtain ⟨uq,cmp⟩ := (cone u).mp uz
    rcases cmp with ux | xu
    · obtain_dep ⟨y,yt⟩ := ((pos.2.1 Y).mp yc).2
      exact yt.1.2 x xy u (qt.1.1 u uq) ux
    exact cover u (sub j V jv u uq) xu
  have zY := (pos.2.2.2.1 Z' Y).mpr ⟨zc,yc,zy⟩
  refine ⟨Z',zc,cone,?_⟩
  intro m lead
  obtain_dep ⟨v,hv,dec⟩ := nr n hn xn m lead
  exact ⟨v,hv,fun P pc pz => dec P pc (tab.trans P Z' Y pc zc yc pz zY)⟩

#print axioms native_all_node_reads
end Formalizations.MeetingMADNegativeInner
