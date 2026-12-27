import Formalizations.MeetingMADNegativeInner.NativeLevelBranch
import Formalizations.MeetingMADNegativeInner.NativePacketCone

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
variable {w A U K D S T s j L F P : M.Domain}

def SpliceBudget_d (w j : M.Domain) : Prop :=
  ∀ f g, DyadicBudget_d pairs w f → DyadicBudget_d pairs w g →
    ∃ h, DyadicBudget_d pairs w h ∧
      (∀ i r, M.mem i j → (Entry_d M i r h ↔ Entry_d M i r f)) ∧
      (∀ i r, ¬ M.mem i j → (Entry_d M i r h ↔ Entry_d M i r g))

theoremₛ native_level_graft
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w)
    (slen : ∃ i, M.mem i w ∧ M.IsSetFunctionFromTo pairs s i D ∧ M.MemberSubset i j)
    (level : ∀ x, M.mem x L ↔ M.mem x T ∧ M.MemberSubset s x ∧
      M.IsSetFunctionFromTo pairs x j D)
    (fn : M.IsSetFunctionFromTo pairs F L P)
    (good : ∀ x Y, Entry_d M x Y F →
      M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y x)
    (splice : SpliceBudget_d Z w j) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      (∀ x, M.mem x Q ↔ ∃ y Y, Entry_d M y Y F ∧ M.mem x Y) ∧
      (∀ x, M.mem x Q → M.MemberSubset s x →
        ∀ i, M.mem i j → M.IsSetFunctionFromTo pairs x i D →
          ∀ a y, Fseq_end_d pairs w y x a → (M.mem y Q ↔ M.mem y T)) ∧
      (∀ y Y, Entry_d M y Y F → ∀ x, M.MemberSubset y x →
        (M.mem x Q ↔ M.mem x Y)) := by
  obtain_dep ⟨Q,qt,sub,sq,union,early,desc⟩ :=
    native_level_union Z hw space free tree hj slen level fn good
  have earlyEdge x (xq : M.mem x Q) (sx : M.MemberSubset s x) i
      (ij : M.mem i j) (fx : M.IsSetFunctionFromTo pairs x i D) :
      ∀ a y, Fseq_end_d pairs w y x a → (M.mem y Q ↔ M.mem y T) := by
    intro a y end'
    refine ⟨sub y,?_⟩
    intro yt
    have iw := (hw.isOrdinal kp).transitive j hj i ij
    obtain_dep ⟨l,hl,fy,lj⟩ := native_len_child_le Z hw space fx (tree.1.1 y yt) ij iw hj end'
    exact early y yt (fun p hp => (Fseq_end_d.subset_l pairs end') p (sx p hp)) l hl fy lj
  have earlyRank x (xq : M.mem x Q) (sx : M.MemberSubset s x) i
      (ij : M.mem i j) (fx : M.IsSetFunctionFromTo pairs x i D) :
      ∀ r, PacketRank_d pairs w A U K D T x r → PacketRank_d pairs w A U K D Q x r :=
    fun r old => packet_rank_of_same_desc Z old (fun a y ext => (earlyEdge x xq sx i ij fx a y ext).symm)
  have rank x (xq : M.mem x Q) (sx : M.MemberSubset s x) :
      ∃ r, PacketRank_d pairs w A U K D Q x r := by
    obtain_dep ⟨i,hi,fx⟩ := (space x).mp (qt.1 x xq)
    by_cases ij : M.mem i j
    · obtain_dep ⟨r,old⟩ := tree.2.2.2.1 x (sub x xq) sx
      exact ⟨r,earlyRank x xq sx i ij fx r old⟩
    obtain_dep ⟨y,Y,yY,xy,yx⟩ := native_level_post Z hw hj level fn good union xq hi fx ij
    obtain_dep ⟨r,ry⟩ := (good y Y yY).2.2.2.2.1 x xy yx
    exact ⟨r,packet_rank_of_desc_equal Z (fun v xv => (desc y Y yY v
      (fun p hp => xv p (yx p hp))).symm) ry⟩
  have budget : PacketBranchBudget_d pairs w A U K D Q s := by
    intro g bg
    have gt : PacketBranch_d pairs w D T g :=
      ⟨bg.1,fun i hi => by
        obtain_dep ⟨x,xq,xr⟩ := bg.2 i hi
        exact ⟨x,sub x xq,xr⟩⟩
    obtain_dep ⟨f,fb,law⟩ := tree.2.2.2.2 g gt
    obtain_dep ⟨y,Y,yY,yr,gy⟩ := native_level_branch Z hw space hj level fn good union desc bg
    obtain_dep ⟨g',gb,law'⟩ := (good y Y yY).2.2.2.2.2 g gy
    obtain_dep ⟨h,hb,before,after⟩ := splice f g' fb gb
    refine ⟨h,hb,?_⟩
    intro i hi x xq xr sx r ir
    have iw := (hw.isOrdinal kp).transitive.memberSubset hi
    have fx := xr.isSetFunctionFromTo bg.1 iw
    by_cases ij : M.mem i j
    · exact earlyRank x xq sx i ij fx r (law i hi x (sub x xq) xr sx r
        ((before i r ij).mp ir))
    have yx : M.MemberSubset y x := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi j hj with eq | lt | gt
      · exact native_restriction_mono Z bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
          yr xr (fun p hp => (eq p).mpr hp)
      · exact (ij lt).elim
      exact native_restriction_mono Z bg.1 ((hw.isOrdinal kp).transitive.memberSubset hj)
        yr xr (((hw.isOrdinal kp).mem hi).transitive.memberSubset gt)
    have xy := (desc y Y yY x yx).mp xq
    exact packet_rank_of_desc_equal Z (fun v xv => (desc y Y yY v
      (fun p hp => xv p (yx p hp))).symm) (law' i hi x xy xr yx r ((after i r ij).mp ir))
  exact ⟨Q,⟨qt,sq,fun x xq => tree.2.2.1 x (sub x xq),rank,budget⟩,sub,union,earlyEdge,desc⟩

#print axioms native_level_graft
end Formalizations.MeetingMADNegativeInner
