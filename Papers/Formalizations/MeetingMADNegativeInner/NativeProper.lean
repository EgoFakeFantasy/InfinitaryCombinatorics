import Formalizations.MeetingMADNegativeInner.NativeProperRun
import Formalizations.MeetingMADNegativeInner.NativePacketGroundBranch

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
variable {w A U K D S C R top N p : M.Domain}

theoremₛ native_packet_master
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (count : M.CardinalLessOrEqual pairs N w)
    (ready : PacketReady pairs w A U K D S C R N)
    (pn : M.mem p N) (pc : M.mem p C) :
    ∃ q, Below_d M C R C q p ∧ Mstr_d M C R C N q := by
  obtain_dep ⟨s,tree⟩ := ((pos.2.1 p).mp pc).2
  obtain_dep ⟨J,inj⟩ := count
  obtain_dep ⟨H,run,init,inside,replies⟩ :=
    native_proper_run Z hw space free ram fnK pos ready inj pn pc tree
  obtain_dep ⟨q,cut,bt,sub⟩ := native_budget_fusion Z hw space fnK run (by
    intro i j T Q ij it jq
    obtain_dep ⟨E,en,which,qc,L,hL,jL,B,stop,front⟩ := replies i j T Q ij it jq
    exact ⟨B,L,hL,fun p hp => jL p ((ij p).mpr (.inl hp)),front,
      fun V u l vb vt hl fu => native_stop_receipt Z hw space fnK free stop vb vt hl fu⟩)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have qp := sub o p (init o empty)
  have qc := (pos.2.1 q).mpr ⟨bt.1.1,s,bt⟩
  have nz : q ≠ C := fun eq => KP.mem_irrefl_d kp C (eq ▸ qc)
  refine ⟨q,⟨qc,nz,(pos.2.2.2.1 q p).mpr ⟨qc,pc,qp⟩⟩,qc,nz,?_⟩
  intro E en dense r hr
  obtain_dep ⟨i,hi,ei⟩ := inj.1.2.2 E en
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨P,fn⟩ := run.1
  obtain_dep ⟨T,_,it⟩ := fn.2.2 i hi
  obtain_dep ⟨Q,_,jq⟩ := fn.2.2 j hj
  obtain_dep ⟨E',en',which,qC,L,hL,jL,B,stop,front⟩ := replies i j T Q ij it jq
  have eq := which E ei
  subst E'
  have rq : M.MemberSubset r q := ((pos.2.2.2.1 r q).mp hr.2.2).2.2
  have rQ : M.MemberSubset r Q := fun x hx => sub j Q jq x (rq x hx)
  obtain_dep ⟨v,br⟩ := ((pos.2.1 r).mp hr.1).2
  obtain_dep ⟨g,bg,vg⟩ := packet_ground_branch_through Z hw free space br br.2.1
  have gQ : PacketBranch_d pairs w D Q g := ⟨bg.1,fun n hn => by
    obtain_dep ⟨x,xr,rest⟩ := bg.2 n hn
    exact ⟨x,rQ x xr,rest⟩⟩
  obtain_dep ⟨l,hl,notL,u,uQ,ur,su,V,vB,vT,vbt,before,desc⟩ := front.2.2.2 g gQ
  have ur' := native_branch_restriction Z hw bg l hl u ur
  obtain_dep ⟨d,dc,de,vd⟩ := ((stop V).mp vB).2.2 dense
  have cover : Laver.Covers_d M C u Q E d :=
    ⟨dc,de,fun x xq ux => vd x ((desc x ux).mp xq)⟩
  obtain_dep ⟨D',dn,cover'⟩ := ready.witness u Q E (front.1.1.1 u uQ)
    (inside j Q jq).1 en ⟨d,cover⟩
  obtain_dep ⟨P',t,pt,pr,ut,comp⟩ := packet_cone_at Z hw space br ur'
  have pd : M.MemberSubset P' D' := by
    intro x xp
    have xu := comp x xp
    have ud := cover'.2.2 u uQ (fun _ h => h)
    obtain_dep ⟨w',dt⟩ := ((pos.2.1 D').mp cover'.1).2
    rcases xu with xu | ux
    · exact dt.1.2 u ud x (pt.1.1 x xp) xu
    exact cover'.2.2 x (rQ x (pr x xp)) ux
  have pp := (pos.2.1 P').mpr ⟨pt.1.1,t,pt⟩
  exact ⟨D',cover'.2.1,dn,P',⟨pp,fun eq => KP.mem_irrefl_d kp C (eq ▸ pp),
    (pos.2.2.2.1 P' r).mpr ⟨pp,hr.1,pr⟩⟩,
    (pos.2.2.2.1 P' D').mpr ⟨pp,cover'.1,pd⟩⟩

theoremₛ native_packet_proper
    (hw : M.IsOmega w) (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top) :
    Proper_d pairs w C R C := by
  intro X inc
  obtain_dep ⟨V,hV,ready⟩ := native_ready_club Z hw alphabet space inc
  exact ⟨V,hV,fun N hn p pn pc _ => native_packet_master Z hw space free ram fnK pos
    (hV.members N hn).2 (ready N hn) pn pc⟩

#print axioms native_packet_master
#print axioms native_packet_proper
end Formalizations.MeetingMADNegativeInner
