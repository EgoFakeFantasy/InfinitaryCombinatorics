import Formalizations.MeetingMADNegativeInner.NativeLevelFront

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
variable {w A U K D S T B s j L F P : M.Domain}

theoremₛ native_level_front_with_labels
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (splice : SpliceBudget_d Z w j)
    (level : ∀ x, M.mem x L ↔ M.mem x T ∧ M.MemberSubset s x ∧ M.IsSetFunctionFromTo pairs x j D)
    (fn : M.IsSetFunctionFromTo pairs F L P)
    (good : ∀ y Y, Entry_d M y Y F → PacketFront_d pairs w A U K D S T B y Y) :
    ∃ Q, PacketLevelFront_d pairs w A U K D S T B s j Q ∧
      ∀ y Y, Entry_d M y Y F → ∀ x, M.MemberSubset y x → (M.mem x Q ↔ M.mem x Y) := by
  have good' y Y (yY : Entry_d M y Y F) :
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y y :=
    ⟨(good y Y yY).2.1,(good y Y yY).1⟩
  obtain_dep ⟨Q,qb,sub,union,early,desc⟩ := native_level_graft Z hw space free tree hj slen level fn good' splice
  refine ⟨Q,⟨qb,sub,early,?_⟩,desc⟩
  intro g bg
  obtain_dep ⟨y,Y,yY,yr,gy⟩ := native_level_branch Z hw space hj level fn good' union desc bg
  have front := good y Y yY
  obtain_dep ⟨n,hn,u,uy,ur,yu,V,vb,vt,vbt,before,vd⟩ := front.2.2 g gy
  have yS := ((level y).mp (fn.input_mem_of_pairMember yY)).2.1
  have fy := yr.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
  have fu := ur.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hn)
  have jn := native_domain_subset Z fy fu yu
  have ge : ¬ M.mem n j := fun nj => KP.mem_irrefl_d kp n (jn n nj)
  refine ⟨n,hn,ge,u,(desc y Y yY u yu).mpr uy,ur,fun p hp => yu p (yS p hp),V,vb,vt,vbt,?_,?_⟩
  · intro x xq sx xu nx r old
    obtain_dep ⟨i,hi,fx⟩ := (space x).mp (qb.1.1 x xq)
    by_cases ij : M.mem i j
    · exact packet_rank_of_same_desc Z old
        (fun a z ext => (early x xq sx i ij fx a z ext).symm)
    have yx : M.MemberSubset y x := by
      rcases native_prefix_compare Z hw space (qb.1.1 x xq)
        (front.1.1.1 y front.1.2.1) (front.1.1.1 u uy) xu yu with xy | yx
      · have ij' := native_domain_subset Z fx fy xy
        rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
        · have e := Z.1.eq_of_same_members i j eq
          subst i
          exact fun t ht => (native_same_domain_subset Z fx fy xy).symm ▸ ht
        · exact (ij lt).elim
        exact (KP.mem_irrefl_d kp j (ij' j gt)).elim
      · exact yx
    have xy := (desc y Y yY x yx).mp xq
    exact packet_rank_of_desc_equal Z (fun v xv => (desc y Y yY v
      (fun p hp => xv p (yx p hp))).symm) (before x xy yx xu nx r old)
  intro x ux
  exact (desc y Y yY x (fun p hp => ux p (yu p hp))).trans (vd x ux)


#print axioms native_level_front_with_labels
end Formalizations.MeetingMADNegativeInner
