import Formalizations.MeetingMADNegativeInner.NativeReadLevel
import Formalizations.MeetingMADNegativeInner.NativeStopSet
import Formalizations.MeetingMADNegativeInner.NativePacketCountable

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
set_predicate PacketReadReply_d / packetReadReply_m (w A U K D S C R H e E s i T Q) in M using I :=
  ⟪Q ∈ C ∧ ∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ L ∈ w, i ⊆ L ∧
      (∀ l, Formula.satisfies_isFunctionFromTo_iff(s,l,D) → l ⊆ i →
        Formula.satisfies_extensionalEq_iff_eq(L,i)) ∧
      ∃ B, packetStopSet_sat_l(w,A,U,K,D,S,C,R,E,j,B) ∧
        packetReadLevel_sat_l(w,A,U,K,D,S,C,R,H,e,T,B,s,L,Q)⟫

variable {w A U K D S C R top H e E s i T a : M.Domain}

/-- The node-specific vector-front operation is supplied by the
literal finite-stop lemma, with no assumptions on fusion/localization
in the input. -/
def NativeVectorFrontSource (w A U K D S C R H E : M.Domain) : Prop :=
  ∀ T s j d B, BudgetTree_d pairs w A U K D S T s →
    M.mem j w → M.mem d w → PacketStopSet_d pairs w A U K D S C R E j B →
    ∃ Q, PacketFront_d pairs w A U K D S T B s Q ∧ Narrow.Reads_d M C R H d Q

theoremₛ native_read_reply
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs w a)
    (addresses : M.IsSetFunctionFromTo pairs e S w)
    (vectors : NativeVectorFrontSource Z w A U K D S C R H E)
    (tree : BudgetTree_d pairs w A U K D S T s) (hi : M.mem i w) :
    ∃ Q, PacketReadReply_d pairs w A U K D S C R H e E s i T Q := by
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨k,hk,fs⟩ := (space s).mp (tree.1.1 s tree.2.1)
  obtain_dep ⟨L,hL,iL,kL,when⟩ :
      ∃ L, M.mem L w ∧ M.MemberSubset i L ∧ M.MemberSubset k L ∧
        (∀ l, M.IsSetFunctionFromTo pairs s l D → M.MemberSubset l i → L=i) := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare k hk i hi with eq | lt | gt
    · exact ⟨i,hi,fun _ h => h,fun p hp => (eq p).mp hp,fun _ _ _ => rfl⟩
    · exact ⟨i,hi,fun _ h => h,((hw.isOrdinal kp).mem hi).transitive.memberSubset lt,fun _ _ _ => rfl⟩
    refine ⟨k,hk,((hw.isOrdinal kp).mem hk).transitive.memberSubset gt,fun _ h => h,?_⟩
    intro l fl li
    have eq := Z.1.eq_of_same_members l k (fun p => (fl.2.1 p).trans (fs.2.1 p).symm)
    subst l
    exact (KP.mem_irrefl_d kp i (li i gt)).elim
  obtain_dep ⟨B,stop⟩ := native_stop_set_exists Z (w := w) (A := A) (U := U) (K := K)
    (D := D) (S := S) (C := C) (R := R) (E := E) (j := j)
  obtain_dep ⟨Q,read⟩ := native_read_level Z hw space free tree hL ⟨k,hk,fs,kL⟩ (B := B)
    (C := C) (R := R) (H := H) (e := e) (by
      intro x xt sx fx
      obtain_dep ⟨T₀,bt,sub,cone⟩ := packet_cone_above Z hw space tree xt sx
      obtain_dep ⟨n,hn,xn⟩ := addresses.2.2 x (tree.1.1 x xt)
      obtain_dep ⟨d,nd,hd⟩ := hw.1.2 n hn
      obtain_dep ⟨Y,front,rd⟩ := vectors T₀ x j d B bt hj hd stop
      have yc := (pos.2.1 Y).mpr ⟨front.1.1.1,x,front.1⟩
      have rank v (vT : M.mem v T₀) (xv : M.MemberSubset x v) :
          ∀ r, PacketRank_d pairs w A U K D T v r →
            PacketRank_d pairs w A U K D T₀ v r := by
        intro r old
        exact packet_rank_of_desc_equal Z
          (fun z vz => ⟨fun zt => (cone z).mpr ⟨zt,Or.inr (fun p hp => vz p (xv p hp))⟩,sub z⟩) old
      refine ⟨Y,native_front_base Z sub rank front,yc,?_⟩
      intro n' hn' xn' i' lead
      have en := addresses.1.2 x n' n xn' xn
      subst n'
      have id : M.mem i' d := (nd i').mpr (lead.elim Or.inl
        (fun eq => Or.inr (fun p => eq ▸ Iff.rfl)))
      obtain_dep ⟨v,dec⟩ := rd i' id
      obtain_dep ⟨P,pc,pY,mark⟩ := dec Y yc (tab.refl Y yc)
      obtain_dep ⟨m,hm,im⟩ := fa.1.2.2 i' ((hw.isOrdinal kp).transitive d hd i' id)
      exact ⟨v,(hw.isOrdinal kp).transitive m hm v (valid P i' v mark m im),dec⟩)
  exact ⟨Q,(pos.2.1 Q).mpr ⟨read.1.1.1.1,s,read.1.1⟩,
    j,hj,ij,L,hL,iL,when,B,stop,read⟩

#print axioms native_read_reply
end Formalizations.MeetingMADNegativeInner
