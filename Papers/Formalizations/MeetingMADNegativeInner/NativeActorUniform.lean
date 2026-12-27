import Formalizations.MeetingMADNegativeInner.NativeActorTreeBound
import Formalizations.MeetingMADNegativeInner.NativePacketGenericBudget
import Formalizations.MeetingMADNegativeInner.NativePacketTrunk

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w A U K D S T s a C R top : M.Domain}

/-- Stronger trees can increase their minimum rank; they cannot lower
it on a node above both trunks. -/
theorem packet_rank_sub_le {Q x r r' : M.Domain} (hw : M.IsOmega w)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (sub : M.MemberSubset Q T)
    (old : PacketRank_d pairs w A U K D T x r)
    (new : PacketRank_d pairs w A U K D Q x r') :
    M.MemberSubset r r' := by
  obtain_dep ⟨i,hi,fx,k,ik,V,vLaw,cv,min⟩ := old
  obtain_dep ⟨j,hj,fx',k',jk,W,wLaw,cw,min'⟩ := new
  have e := Z.1.eq_of_same_members i j (fun z => (fx.2.1 z).trans (fx'.2.1 z).symm)
  subst j
  have e := fnK.1.2 i k k' ik jk
  subst k'
  have WV : M.MemberSubset W V := by
    intro p hp
    obtain_dep ⟨pd,y,yQ,ep⟩ := (wLaw p).mp hp
    exact (vLaw p).mpr ⟨pd,y,sub y yQ,ep⟩
  have ko := (hw.isOrdinal kp).mem cv.1
  rcases KP.ordinal_trichotomy_l kp (ko.mem min.1.2.1) (ko.mem min'.1.2.1) with e | e | e
  · exact e ▸ (fun _ h => h)
  · exact (ko.mem min'.1.2.1).transitive.memberSubset e
  · exact (min.2 r' e (richAt_mono Z min'.1 WV)).elim

theorem actor_tree_bound_sub {Q t : M.Domain} (hw : M.IsOmega w)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (old : BudgetTree_d pairs w A U K D S T s)
    (bound : ActorTreeBound_d pairs w A U K D T s a)
    (sub : M.MemberSubset Q T) (st : M.MemberSubset s t) :
    ActorTreeBound_d pairs w A U K D Q t a := by
  intro x xQ tx r nr y yQ p ep
  have xt := sub x xQ
  have sx : M.MemberSubset s x := fun z hz => tx z (st z hz)
  obtain_dep ⟨r₀,oldr⟩ := old.2.2.2.1 x xt sx
  obtain_dep ⟨X,law,small⟩ := bound x xt sx r₀ oldr y (sub y yQ) p ep
  exact ⟨X,law,CantorMass.trans Z small (CantorMass.inc Z (packet_rank_sub_le Z hw fnK sub oldr nr))⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ActorUniformCondition_d / actorUniformCondition_m (w A U K D S T a o) in M using I :=
  ⟪∃ t, budgetTree_sat_l(w,A,U,K,D,S,T,t) ∧
    packetUniformSmall_sat_l(w,A,U,K,D,T,t,o) ∧
    actorTreeBound_sat_l(w,A,U,K,D,T,t,a)⟫

/-- For each old actor the actual generic meets a condition which
simultaneously gives an overlap bound and uniformly small exact
finite rank receipts. This condition is allowed to depend on the actor. -/
theoremₛ actor_uniform_condition_dense (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) (fnK : M.IsSetFunctionFromTo pairs K w w)
    (sel : NativeSelective pairs w A U) (ha : M.mem a A)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {o : M.Domain} (ho : M.mem o w) :
    ∃ T, G T ∧ ActorUniformCondition_d pairs w A U K D S T a o := by
  let ρ := ((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push a).push o
  let φ : UnarySchema 8 := {
    code := closedₛ actorUniformCondition_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) .newest (.bound 2) (.bound 1) }
  have read T : φ.denote ρ T ↔ ActorUniformCondition_d pairs w A U K D S T a o :=
    readₛ actorUniformCondition_sat_l pairs Z.1 (ρ.push T)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) .newest (.bound 2) (.bound 1)
  suffices h : ∃ T, G T ∧ φ.denote ρ T from by
    obtain_dep ⟨T,hT,ht⟩ := h
    exact ⟨T,hT,(read T).mp ht⟩
  apply Mathias.meet Z gen φ ρ
  intro T hT
  obtain_dep ⟨t,tree⟩ := ((pos.2.1 T).mp hT).2
  obtain_dep ⟨Q,qt,sub,bound⟩ := actor_clip_tree Z hw space fnK sel ha tree
  obtain_dep ⟨P,v,pt,pq,uniform⟩ := packet_uniform_small_cone Z hw space qt ho
  have tv := packet_trunk_le Z hw sel.free.infinite space qt pt pq
  have bound' := actor_tree_bound_sub Z hw fnK qt bound pq tv
  have pC := (pos.2.1 P).mpr ⟨pt.1.1,v,pt⟩
  exact ⟨P,pC,(pos.2.2.2.1 P T).mpr ⟨pC,hT,fun x hx => sub x (pq x hx)⟩,
    (read P).mpr ⟨v,pt,uniform,bound'⟩⟩

#print axioms packet_rank_sub_le
#print axioms actor_tree_bound_sub
#print axioms actor_uniform_condition_dense
end Formalizations.MeetingMADNegativeInner
