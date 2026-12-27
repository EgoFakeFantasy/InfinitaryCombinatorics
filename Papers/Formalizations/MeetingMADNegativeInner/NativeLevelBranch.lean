import Formalizations.MeetingMADNegativeInner.NativeLevelUnion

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
variable {w A U K D S T s j L F P Q : M.Domain}

theoremₛ native_level_branch
    (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) (hj : M.mem j w)
    (level : ∀ x, M.mem x L ↔ M.mem x T ∧ M.MemberSubset s x ∧
      M.IsSetFunctionFromTo pairs x j D)
    (fn : M.IsSetFunctionFromTo pairs F L P)
    (good : ∀ x Y, Entry_d M x Y F →
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y x)
    (union : ∀ x, M.mem x Q ↔ ∃ y Y, Entry_d M y Y F ∧ M.mem x Y)
    (desc : ∀ y Y, Entry_d M y Y F → ∀ x, M.MemberSubset y x →
        (M.mem x Q ↔ M.mem x Y))
    {g : M.Domain} (bg : PacketBranch_d pairs w D Q g) :
    ∃ u Y, Entry_d M u Y F ∧ M.IsRestrictionOf pairs u g j ∧
      PacketBranch_d pairs w D Y g := by
  obtain_dep ⟨u,uq,ur⟩ := bg.2 j hj
  obtain_dep ⟨v,Y,vY,uy⟩ := (union u).mp uq
  have yb := (good v Y vY).2
  have fu := ur.isSetFunctionFromTo bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
  have fv := ((level v).mp (fn.input_mem_of_pairMember vY)).2.2
  have ev : u=v := ((yb.2.2.1 u uy).2).elim
    (native_same_domain_subset Z fu fv)
    (fun h => (native_same_domain_subset Z fv fu h).symm)
  subst v
  refine ⟨u,Y,vY,ur,bg.1,?_⟩
  intro i hi
  obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
  have iw := (hw.isOrdinal kp).transitive.memberSubset hi
  have jw := (hw.isOrdinal kp).transitive.memberSubset hj
  have fx := xr.isSetFunctionFromTo bg.1 iw
  have xs := (space x).mpr ⟨i,hi,fx⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | ij | ji
  · have xu := native_restriction_mono Z bg.1 iw xr ur (fun t ht => (eq t).mp ht)
    exact ⟨x,yb.1.2 u yb.2.1 x xs xu,xr⟩
  · have xu := native_restriction_mono Z bg.1 iw xr ur
      (((hw.isOrdinal kp).mem hj).transitive.memberSubset ij)
    exact ⟨x,yb.1.2 u yb.2.1 x xs xu,xr⟩
  have ux := native_restriction_mono Z bg.1 jw ur xr
    (((hw.isOrdinal kp).mem hi).transitive.memberSubset ji)
  exact ⟨x,(desc u Y vY x ux).mp xq,xr⟩

theoremₛ native_level_post
    (hw : M.IsOmega w) (hj : M.mem j w)
    (level : ∀ x, M.mem x L ↔ M.mem x T ∧ M.MemberSubset s x ∧
      M.IsSetFunctionFromTo pairs x j D)
    (fn : M.IsSetFunctionFromTo pairs F L P)
    (good : ∀ x Y, Entry_d M x Y F →
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y x)
    (union : ∀ x, M.mem x Q ↔ ∃ y Y, Entry_d M y Y F ∧ M.mem x Y)
    {x i} (xq : M.mem x Q) (hi : M.mem i w) (fx : M.IsSetFunctionFromTo pairs x i D)
    (post : ¬ M.mem i j) :
    ∃ y Y, Entry_d M y Y F ∧ M.mem x Y ∧ M.MemberSubset y x := by
  obtain_dep ⟨y,Y,yY,xy⟩ := (union x).mp xq
  refine ⟨y,Y,yY,xy,?_⟩
  have fy := ((level y).mp (fn.input_mem_of_pairMember yY)).2.2
  rcases ((good y Y yY).2.2.2.1 x xy).2 with x_y | y_x
  · have ij := native_domain_subset Z fx fy x_y
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
    · have e := Z.1.eq_of_same_members i j eq
      subst i
      have ex := native_same_domain_subset Z fx fy x_y
      subst x
      exact fun _ h => h
    · exact (post lt).elim
    exact (KP.mem_irrefl_d kp j (ij j gt)).elim
  · exact y_x

#print axioms native_level_branch
#print axioms native_level_post
end Formalizations.MeetingMADNegativeInner
