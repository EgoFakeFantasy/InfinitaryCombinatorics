import Formalizations.MeetingMADNegativeInner.NativeStopSet
import Formalizations.MeetingMADNegativeInner.NativePacketCountable
import LaverClub

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.ZFC

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketReply_d / packetReply_m (w A U K D S C R s j T E Q) in M using I :=
  ⟪Q ∈ C ∧ ∃ L ∈ w, j ⊆ L ∧
    ∃ B, packetStopSet_sat_l(w,A,U,K,D,S,C,R,E,j,B) ∧
      packetLevelFront_sat_l(w,A,U,K,D,S,T,B,s,L,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketReplyTag_d / packetReplyTag_m (w A U K D S C R l T E Q) in M using I :=
  ⟪∃ s j, kpair_sat_l(l,s,j) ∧ packetReply_sat_l(w,A,U,K,D,S,C,R,s,j,T,E,Q)⟫

structure PacketReady (I : kpair_convention_l.Interpretation M)
    (w A U K D S C R N : M.Domain) : Prop where
  refineTree : ∀ s j T E, M.mem s S → M.mem j w → M.mem T N → M.mem E N →
    (∃ Q, PacketReply_d I w A U K D S C R s j T E Q) →
    ∃ Q, M.mem Q N ∧ PacketReply_d I w A U K D S C R s j T E Q
  witness : ∀ v Q E, M.mem v S → M.mem Q N → M.mem E N →
    (∃ d, Laver.Covers_d M C v Q E d) → ∃ d, M.mem d N ∧ Laver.Covers_d M C v Q E d

variable {w A U K D S C R top s j T E N X : M.Domain}

theoremₛ native_reply_exists
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tree : BudgetTree_d pairs w A U K D S T s) (hj : M.mem j w) :
    ∃ Q, PacketReply_d pairs w A U K D S C R s j T E Q := by
  obtain_dep ⟨i,hi,fs⟩ := (space s).mp (tree.1.1 s tree.2.1)
  obtain_dep ⟨L,hL,jL,iL⟩ : ∃ L, M.mem L w ∧ M.MemberSubset j L ∧ M.MemberSubset i L := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact ⟨j,hj,fun _ h => h,fun p hp => (eq p).mp hp⟩
    · exact ⟨j,hj,fun _ h => h,((hw.isOrdinal kp).mem hj).transitive.memberSubset lt⟩
    exact ⟨i,hi,((hw.isOrdinal kp).mem hi).transitive.memberSubset gt,fun _ h => h⟩
  obtain_dep ⟨B,stop⟩ := native_stop_set_exists Z (w:=w) (A:=A) (U:=U) (K:=K)
    (D:=D) (S:=S) (C:=C) (R:=R) (E:=E) (j:=j)
  obtain_dep ⟨Q,front⟩ := native_level_dense_front Z hw space free ram fnK tree hL
    ⟨i,hi,fs,iL⟩ (B := B) (fun Q t bt _ => native_stop_dense Z hw space free pos hj stop bt)
  exact ⟨Q,(pos.2.1 Q).mpr ⟨front.1.1.1,s,front.1⟩,L,hL,jL,B,stop,front⟩

theoremₛ native_ready_club
    (hw : M.IsOmega w) (alphabet : PacketAlphabet_d pairs w D)
    (space : Fseq_space_d pairs w D S) (inc : M.MemberSubset C X) :
    ∃ V, Cc_club_d pairs w X V ∧ ∀ N, M.mem N V → PacketReady pairs w A U K D S C R N := by
  have small := native_packet_countable Z hw alphabet space
  obtainₛ L,prod := ⟪S × w⟫ using pairs
  have size := ZF.countable_product_l pairs zf hw small
    (ZF.exists_inclusionInjection zf pairs (show M.MemberSubset w w from fun _ h => h)) prod
  let ρ := ((((((((Definable.nilEnv w).push w).push A).push U).push K).push D).push S).push C).push R
  let φ : UnarySchema (8+1+2) := {
    code := closedₛ packetReplyTag_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read l p E q :
      φ.denote (((ρ.push l).push p).push E) q ↔ PacketReplyTag_d pairs w A U K D S C R l p E q :=
    readₛ packetReplyTag_sat_l pairs Z.1 ((((ρ.push l).push p).push E).push q)
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let η := (Definable.nilEnv C).push C
  let ψ : UnarySchema (1+1+2) := {
    code := closedₛ Laver.covers_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hit v q D d : ψ.denote (((η.push v).push q).push D) d ↔ Laver.Covers_d M C v q D d :=
    readₛ Laver.covers_sat_l M ((((η.push v).push q).push D).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,hG,_⟩ := ZFC.cc_all_l pairs Z hw X
  obtain_dep ⟨V,hV,first⟩ := labelled_club pairs Z hw size hG φ ρ
  obtain_dep ⟨W,hW,second⟩ := labelled_club pairs Z hw small hV ψ η
  refine ⟨W,hW,fun N hn => ⟨?_,?_⟩⟩
  · intro s j T E hs hj tn en
    rintro ⟨Q,reply⟩
    obtain_dep ⟨l,pair⟩ := pairs.total s j
    obtain_dep ⟨Y,yn,tag⟩ := (first N (second N hn).1).2 l T E
      ((prod l).mpr ⟨s,hs,j,hj,pair⟩) tn en
      ⟨Q,inc Q reply.1,(read l T E Q).mpr ⟨s,j,pair,reply⟩⟩
    obtain_dep ⟨s',j',code,h⟩ := (read l T E Y).mp tag
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
    exact ⟨Y,yn,h⟩
  intro v q E vs qn en
  rintro ⟨d,hd⟩
  obtain_dep ⟨Y,yn,key⟩ := (second N hn).2 v q E vs qn en
    ⟨d,inc d hd.1,(hit v q E d).mpr hd⟩
  exact ⟨Y,yn,(hit v q E Y).mp key⟩

#print axioms native_reply_exists
#print axioms native_ready_club
end Formalizations.MeetingMADNegativeInner
