import Formalizations.MeetingMADNegativeInner.NativeTailTransfer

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
set_predicate PacketTailReceipt_d / packetTailReceipt_m (w A U K D V u j l) in M using I :=
  ⟪∀ g, packetBranch_sat_l(w,D,V,g) → ∃ f,
    Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧ dyadicTailSmall_sat_l(w,f,j,l) ∧
    ∀ i ∈ w, ∀ x ∈ V, Formula.satisfies_isRestriction_iff(x,g,i) → u ⊆ x →
      ∀ r, entry_sat_l(i,r,f) → packetRank_sat_l(w,A,U,K,D,V,x,r)⟫

variable {w A U K D S T Q B s g o f h j L : M.Domain}

theoremₛ native_front_tail_receipt
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
(front : PacketLevelFront_d pairs w A U K D S T B s L Q)
    (small : ∀ V u l, M.mem V B → BudgetTree_d pairs w A U K D S V u →
      M.mem l w → M.IsSetFunctionFromTo pairs u l D →
        M.MemberSubset j l ∧ PacketTailReceipt_d pairs w A U K D V u j l)
    (bg : PacketBranch_d pairs w D Q g)
    (rs : PacketRankSequence_d pairs w A U K D T s g o f)
    (rs' : PacketRankSequence_d pairs w A U K D Q s g o h) :
    ∃ l, M.mem l w ∧ M.MemberSubset j l ∧ DyadicTailSmall_d pairs w h j l ∧
      ∀ i, M.mem i l → ∀ r, Entry_d M i r h → Entry_d M i r f := by
  obtain_dep ⟨l,hl,notL,u,uq,ur,su,V,vb,vt,vbt,before,desc⟩ := front.2.2.2 g bg
  have lw := (hw.isOrdinal kp).transitive.memberSubset hl
  have fu := ur.isSetFunctionFromTo bg.1 lw
  have bv := packet_branch_desc Z hw space bg vbt.1 vbt.2.1 hl ur desc
  obtain ⟨jl,sm⟩ := small V u l vb vbt hl fu
  obtain_dep ⟨f',fn',tail,law⟩ := sm g bv
  have same := native_tail_rank_agree Z hw fnK bg bv hl ur su desc rs' fn' law
  refine ⟨l,hl,jl,dyadic_tail_transfer Z tail same,?_⟩
  have gt : PacketBranch_d pairs w D T g := ⟨bg.1,fun i hi => by
    obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
    exact ⟨x,front.2.1 x xq,xr⟩⟩
  intro i il r ir
  have hi := (hw.isOrdinal kp).transitive l hl i il
  obtain_dep ⟨r',_,ir'⟩ := rs.1.2.2 i hi
  obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
  have iw := (hw.isOrdinal kp).transitive.memberSubset hi
  have fx := xr.isSetFunctionFromTo bg.1 iw
  have xu := native_restriction_mono Z bg.1 iw xr ur
    (((hw.isOrdinal kp).mem hl).transitive.memberSubset il)
  have ux : ¬ M.MemberSubset u x := fun ux =>
    KP.mem_irrefl_d kp i (native_domain_subset Z fu fx ux i il)
  have eq : r=r' := by
    rcases native_rank_sequence_read Z hw bg rs' xr ir with yes | no
    · rcases native_rank_sequence_read Z hw gt rs xr ir' with yes' | no'
      · exact packet_rank_unique Z hw fnK yes.2
          (before x xq yes.1 xu ux r' yes'.2)
      exact (no'.1 yes.1).elim
    · rcases native_rank_sequence_read Z hw gt rs xr ir' with yes' | no'
      · exact (no.1 yes'.1).elim
      exact no.2.trans no'.2.symm
  exact eq.symm ▸ ir'

#print axioms native_front_tail_receipt
end Formalizations.MeetingMADNegativeInner

