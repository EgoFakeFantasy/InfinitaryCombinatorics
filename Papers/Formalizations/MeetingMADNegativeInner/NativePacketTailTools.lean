import Formalizations.MeetingMADNegativeInner.NativePacketTree
import Formalizations.MeetingMADNegativeInner.NativeDyadicTail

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

variable {w A U K D S T : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketScaledTail_d / packetScaledTail_m (w f j a n) in M using I :=
  ⟪n ∈ w ∧ ∃ R P J H, dyadicTailCode_sat_l(f,a,n,R) ∧
    Formula.satisfies_isPowerSet_iff(P,n) ∧ Formula.satisfies_isPowerSet_iff(J,j) ∧
    Formula.satisfies_isCartesianProduct_iff(H,J,R) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(H,P)⟫

/-- At a fixed endpoint, passing to a literal smaller tail token set
cannot increase the scaled finite cardinal bound. -/
theoremₛ packet_scaled_subset {f f' j a a' n : M.Domain}
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs f w w)
    (h : PacketScaledTail_d pairs w f' j a' n)
    (sub : ∀ p, DyadicToken_d M f n p → ¬PrefixToken_d M a p →
      DyadicToken_d M f' n p ∧ ¬PrefixToken_d M a' p) :
    PacketScaledTail_d pairs w f j a n := by
  obtain_dep ⟨hn,R,P,J,H,code,pow,powJ,prod,le⟩ := h
  obtain_dep ⟨X,mass⟩ := dyadic_mass_exists Z hw fn hn
  obtain_dep ⟨_,R',_,tail,_⟩ := dyadic_early_tail_exists Z (a := a) mass
  have rr : M.MemberSubset R' R := by
    intro p hp
    obtain ⟨token,notpre⟩ := (tail p).mp hp
    exact (code p).mpr (sub p token notpre)
  obtain_dep ⟨H',prod'⟩ := ZF.exists_cartesianProduct zf pairs J R'
  have hh : M.MemberSubset H' H := by
    intro p hp
    obtain_dep ⟨i,hi,x,hx,pair⟩ := (prod' p).mp hp
    exact (prod p).mpr ⟨i,hi,x,rr x hx,pair⟩
  exact ⟨hn,R',P,J,H',tail,pow,powJ,prod',
    CantorMass.trans Z (ZF.exists_inclusionInjection zf pairs hh) le⟩

theorem packet_scaled_later_start {f j a b n}
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs f w w)
    (h : PacketScaledTail_d pairs w f j a n) (ab : M.MemberSubset a b) :
    PacketScaledTail_d pairs w f j b n := by
  apply packet_scaled_subset Z hw fn h
  intro p token no
  exact ⟨token,fun yes => no (by
    obtain_dep ⟨i,hi,q,pair⟩ := yes
    exact ⟨i,ab i hi,q,pair⟩)⟩

/-- Same literal charges on the relevant interval imply the
required scaled-tail upper bound. -/
theorem packet_scaled_agree {f f' j a n}
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs f w w)
    (h : PacketScaledTail_d pairs w f' j a n)
    (agree : ∀ i r, M.mem i n → ¬M.mem i a → Entry_d M i r f → Entry_d M i r f') :
    PacketScaledTail_d pairs w f j a n := by
  apply packet_scaled_subset Z hw fn h
  intro p token no
  obtain_dep ⟨i,hi,r,b,B,q,ir,br,bn,prev,aq,iq⟩ := token
  have noti : ¬M.mem i a := fun ha => no ⟨i,ha,q,iq⟩
  exact ⟨⟨i,hi,r,b,B,q,agree i r hi noti ir,br,bn,prev,aq,iq⟩,no⟩

/-- Empty tail interval: there are no literal tokens to charge. -/
theoremₛ packet_scaled_self {f j n : M.Domain}
    (hw : M.IsOmega w) (hn : M.mem n w) : PacketScaledTail_d pairs w f j n n := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have code : DyadicTailCode_d M f n n o := by
    intro p
    constructor
    · intro h
      exact (empty p h).elim
    · rintro ⟨token,no⟩
      obtain_dep ⟨i,hi,r,a,B,q,_,_,_,_,_,iq⟩ := token
      exact (no ⟨i,hi,q,iq⟩).elim
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨J,powJ⟩ := ZF.exists_powerSet zf j
  obtain_dep ⟨H,prod⟩ := ZF.exists_cartesianProduct zf pairs J o
  have sub : M.MemberSubset H P := by
    intro p hp
    obtain_dep ⟨x,hx,y,hy,pair⟩ := (prod p).mp hp
    exact (empty y hy).elim
  exact ⟨hn,o,P,J,H,code,pow,powJ,prod,ZF.exists_inclusionInjection zf pairs sub⟩

theorem packet_domain_subset {v s a n}
    (fv : M.IsSetFunctionFromTo pairs v a D)
    (fs : M.IsSetFunctionFromTo pairs s n D)
    (vs : M.MemberSubset v s) : M.MemberSubset a n := by
  intro i hi
  obtain_dep ⟨x,_,p,pair,hp⟩ := fv.2.2 i hi
  exact fs.input_mem_of_pairMember ⟨p,pair,vs p hp⟩

theorem packet_restriction_subset {u s i n}
    (rest : M.IsRestrictionOf pairs u s i)
    (fs : M.IsSetFunctionFromTo pairs s n D) (inc : M.MemberSubset i n) :
    M.MemberSubset u s := by
  have fu := rest.isSetFunctionFromTo fs inc
  intro p hp
  obtain_dep ⟨a,x,pair⟩ := fu.1.1 p hp
  obtain_dep ⟨q,pq,hq⟩ := ((rest.2 a x).mp ⟨p,pair,hp⟩).2
  exact ((pairs).unique pair pq).symm ▸ hq

/-- The literal restriction to an intermediate length remains
a tree node and includes the given earlier prefix. -/
theoremₛ packet_intermediate_prefix (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T) {v s a i n}
    (hs : M.mem s T) (hi : M.mem i w)
    (fv : M.IsSetFunctionFromTo pairs v a D)
    (fs : M.IsSetFunctionFromTo pairs s n D)
    (vs : M.MemberSubset v s) (ai : M.MemberSubset a i) (in' : M.MemberSubset i n) :
    ∃ u, M.mem u T ∧ M.IsSetFunctionFromTo pairs u i D ∧ M.IsRestrictionOf pairs u s i ∧
      M.MemberSubset v u := by
  obtain_dep ⟨u,rest⟩ := ZF.exists_restriction zf pairs s i
  have fu := rest.isSetFunctionFromTo fs in'
  have us := (space u).mpr ⟨i,hi,fu⟩
  have ut := tree.2 s hs u us (packet_restriction_subset Z rest fs in')
  refine ⟨u,ut,fu,rest,?_⟩
  intro p hp
  obtain_dep ⟨b,x,pair⟩ := fv.1.1 p hp
  have bx : Entry_d M b x v := ⟨p,pair,hp⟩
  have bi := ai b (fv.input_mem_of_pairMember bx)
  obtain_dep ⟨q,pq,hq⟩ := (rest.2 b x).mpr ⟨bi,p,pair,vs p hp⟩
  exact ((pairs).unique pair pq).symm ▸ hq

/-- If this finite node is included in the branch, its restriction
is also the literal branch restriction. -/
theorem packet_restriction_extend {u s g i n}
    (fu : M.IsSetFunctionFromTo pairs u i D)
    (fs : M.IsSetFunctionFromTo pairs s n D)
    (fg : M.IsSetFunctionFromTo pairs g w D)
    (rest : M.IsRestrictionOf pairs u s i) (inc : M.MemberSubset i n)
    (sg : M.MemberSubset s g) : M.IsRestrictionOf pairs u g i := by
  have us := packet_restriction_subset Z rest fs inc
  refine ⟨fu.1.1,?_⟩
  intro a x
  constructor
  · rintro ⟨p,pair,hp⟩
    exact ⟨fu.input_mem_of_pairMember ⟨p,pair,hp⟩,p,pair,sg p (us p hp)⟩
  · rintro ⟨ha,ax⟩
    obtain_dep ⟨y,_,p,pair,hp⟩ := fu.2.2 a ha
    exact (fg.1.2 a y x ⟨p,pair,sg p (us p hp)⟩ ax) ▸
      (show Entry_d M a y u from ⟨p,pair,hp⟩)

end Formalizations.MeetingMADNegativeInner