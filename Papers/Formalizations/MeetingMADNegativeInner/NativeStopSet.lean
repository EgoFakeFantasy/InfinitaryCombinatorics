import Formalizations.MeetingMADNegativeInner.NativeFusionComplete
import Formalizations.MeetingMADNegativeInner.NativePacketUniformCone
import Formalizations.MeetingMADNegativeInner.NativePacketTrunk
import LaverClub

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
set_predicate PacketLateSmall_d / packetLateSmall_m (w A U K D S Y j) in M using I :=
  ⟪∃ u l, budgetTree_sat_l(w,A,U,K,D,S,Y,u) ∧ l ∈ w ∧
    Formula.satisfies_isFunctionFromTo_iff(u,l,D) ∧ j ⊆ l ∧
    packetUniformSmall_sat_l(w,A,U,K,D,Y,u,j)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketStopSet_d / packetStopSet_m (w A U K D S C R E j B) in M using I :=
  ⟪∀ Y, Y ∈ B ↔ Y ∈ C ∧ packetLateSmall_sat_l(w,A,U,K,D,S,Y,j) ∧
    (dense_set_sat_l(C,R,C,E) → ∃ d ∈ C, d ∈ E ∧ Y ⊆ d)⟫

variable {w A U K D S C R top E j B : M.Domain}

theoremₛ native_stop_set_exists :
    ∃ B, PacketStopSet_d pairs w A U K D S C R E j B := by
  obtainₛ B,law := ⟪Y ∈ C | packetLateSmall_sat_l(w,A,U,K,D,S,Y,j) ∧
    (dense_set_sat_l(C,R,C,E) → ∃ d ∈ C, d ∈ E ∧ Y ⊆ d)⟫ using pairs
  exact ⟨B,law⟩

theoremₛ native_late_small_dense
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (hj : M.mem j w)
    {T s} (tree : BudgetTree_d pairs w A U K D S T s) :
    ∃ Y u, BudgetTree_d pairs w A U K D S Y u ∧ M.MemberSubset Y T ∧
      PacketLateSmall_d pairs w A U K D S Y j := by
  obtain_dep ⟨i,hi,fs⟩ := (space s).mp (tree.1.1 s tree.2.1)
  obtain_dep ⟨t,tt,st,ft,tlen⟩ : ∃ t, M.mem t T ∧ M.MemberSubset s t ∧
      (∃ l, M.mem l w ∧ M.IsSetFunctionFromTo pairs t l D) ∧
      ∀ l, M.IsSetFunctionFromTo pairs t l D → M.MemberSubset j l := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact ⟨s,tree.2.1,fun _ h => h,⟨i,hi,fs⟩,fun l fl p hp =>
        (Z.1.eq_of_same_members i l (fun q => (fs.2.1 q).trans (fl.2.1 q).symm)) ▸ (eq p).mpr hp⟩
    · obtain_dep ⟨t,tt,st,ft⟩ := native_extend_level Z hw space free tree j hj s tree.2.1
        (fun _ h => h) ⟨i,hi,fs,((hw.isOrdinal kp).mem hj).transitive.memberSubset lt⟩
      exact ⟨t,tt,st,⟨j,hj,ft⟩,fun l fl p hp =>
        (Z.1.eq_of_same_members j l (fun q => (ft.2.1 q).trans (fl.2.1 q).symm)) ▸ hp⟩
    exact ⟨s,tree.2.1,fun _ h => h,⟨i,hi,fs⟩,fun l fl p hp =>
      (Z.1.eq_of_same_members i l (fun q => (fs.2.1 q).trans (fl.2.1 q).symm)) ▸
        ((hw.isOrdinal kp).mem hi).transitive j gt p hp⟩
  obtain_dep ⟨Q,bq,sub,cone⟩ := packet_cone_above Z hw space tree tt st
  obtain_dep ⟨Y,u,by',yq,small⟩ := packet_uniform_small_cone Z hw space bq hj
  obtain_dep ⟨l,hl,fu⟩ := (space u).mp (by'.1.1 u by'.2.1)
  obtain_dep ⟨m,hm,ft⟩ := ft
  have tu := packet_trunk_le Z hw free space bq by' yq
  have ml := native_domain_subset Z ft fu tu
  exact ⟨Y,u,by',fun x hx => sub x (yq x hx),u,l,by',hl,fu,
    fun p hp => ml p (tlen m ft p hp),small⟩

theoremₛ native_stop_dense
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (hj : M.mem j w)
    (stop : PacketStopSet_d pairs w A U K D S C R E j B)
    {Q t} (tree : BudgetTree_d pairs w A U K D S Q t) :
    ∃ Y u, M.mem Y B ∧ BudgetTree_d pairs w A U K D S Y u ∧
      M.MemberSubset Y Q ∧ M.MemberSubset t u := by
  have qc := (pos.2.1 Q).mpr ⟨tree.1.1,t,tree⟩
  by_cases dense : Dense_set_d M C R C E
  · obtain_dep ⟨d,dq,de⟩ := dense.2 Q qc (fun eq => KP.mem_irrefl_d kp C (eq ▸ qc))
    obtain_dep ⟨v,dt⟩ := ((pos.2.1 d).mp dq.1).2
    obtain_dep ⟨Y,u,bt,yd,sm⟩ := native_late_small_dense Z hw space free hj dt
    have yc := (pos.2.1 Y).mpr ⟨bt.1.1,u,bt⟩
    have sub : M.MemberSubset Y Q := fun x hx => ((pos.2.2.2.1 d Q).mp dq.2.2).2.2 x (yd x hx)
    exact ⟨Y,u,(stop Y).mpr ⟨yc,sm,fun _ => ⟨d,dq.1,de,yd⟩⟩,bt,sub,
      packet_trunk_le Z hw free space tree bt sub⟩
  obtain_dep ⟨Y,u,bt,sub,sm⟩ := native_late_small_dense Z hw space free hj tree
  exact ⟨Y,u,(stop Y).mpr ⟨(pos.2.1 Y).mpr ⟨bt.1.1,u,bt⟩,sm,fun h => (dense h).elim⟩,
    bt,sub,packet_trunk_le Z hw free space tree bt sub⟩

theoremₛ native_stop_receipt
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (stop : PacketStopSet_d pairs w A U K D S C R E j B)
    {Y u l} (yb : M.mem Y B) (bt : BudgetTree_d pairs w A U K D S Y u)
    (_hl : M.mem l w) (fu : M.IsSetFunctionFromTo pairs u l D) :
    M.MemberSubset j l ∧ PacketTailReceipt_d pairs w A U K D Y u j l := by
  obtain_dep ⟨v,m,vt,hm,fv,jm,small⟩ := ((stop Y).mp yb).2.1
  have equiv := Z.1.eq_of_same_members u v (fun x => ⟨
    packet_trunk_le Z hw free space bt vt (fun _ h => h) x,
    packet_trunk_le Z hw free space vt bt (fun _ h => h) x⟩)
  subst v
  have eq := Z.1.eq_of_same_members m l (fun q => (fv.2.1 q).trans (fu.2.1 q).symm)
  subst m
  refine ⟨jm,?_⟩
  obtain_dep ⟨a,ha,fa,law⟩ := packet_uniform_branch_small Z hw space fnK bt small
  have ea := Z.1.eq_of_same_members a l (fun q => (fa.2.1 q).trans (fu.2.1 q).symm)
  subst a
  intro g bg
  obtain_dep ⟨f,budget,ranks,tail⟩ := law g bg
  exact ⟨f,budget.1,tail,ranks⟩

#print axioms native_late_small_dense
#print axioms native_stop_dense
#print axioms native_stop_receipt
end Formalizations.MeetingMADNegativeInner

