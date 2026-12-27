import Formalizations.MeetingMADNegativeInner.NativeGraftBranch
import Formalizations.MeetingMADNegativeInner.NativePacketTree

/-!
# Native rank preservation under a literal union of child cones
-/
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
variable {w A U K D S T Q s R F P : M.Domain}

theoremₛ packet_rank_of_desc_equal {x r}
    (desc : ∀ v, M.MemberSubset x v → (M.mem v T ↔ M.mem v Q))
    (old : PacketRank_d pairs w A U K D T x r) :
    PacketRank_d pairs w A U K D Q x r := by
  obtain_dep ⟨i,hi,fn,k,ik,B,br,row,mr⟩ := old
  have newRow : PacketSuccRow_d pairs w D Q x B := by
    intro a
    constructor
    · intro ha
      obtain_dep ⟨ad,v,vt,ext⟩ := (br a).mp ha
      exact ⟨ad,v,(desc v (Fseq_end_d.subset_l pairs ext)).mp vt,ext⟩
    · rintro ⟨ad,v,vq,ext⟩
      exact (br a).mpr ⟨ad,v,(desc v (Fseq_end_d.subset_l pairs ext)).mpr vq,ext⟩
  exact ⟨i,hi,fn,k,ik,B,newRow,row,mr⟩

theoremₛ native_graft_rank
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : Tree_d (M := M) S T) (hs : M.mem s T)
    (fn : M.IsSetFunctionFromTo pairs F R P)
    (good : ∀ a Y, Entry_d M a Y F →
      ∃ u, Fseq_end_d pairs w u s a ∧
        M.MemberSubset Y T ∧ BudgetTree_d pairs w A U K D S Y u)
    {i k r} (hi : M.mem i w) (fs : M.IsSetFunctionFromTo pairs s i D)
    (ik : Entry_d M i k K) (card : PacketRow_d pairs w k R)
    (nonempty : ∃ a, M.mem a R) (rich : MinRich_d pairs w A U k r R)
    (subD : M.MemberSubset R D) :
    ∃ Q, Tree_d (M := M) S Q ∧ M.MemberSubset Q T ∧ M.mem s Q ∧
      (∀ x, M.mem x Q ↔ ∃ a Y, Entry_d M a Y F ∧ M.mem x Y) ∧
      (∀ x, M.mem x Q → PacketValidWord_d pairs w K D x ∧
        (M.MemberSubset x s ∨ M.MemberSubset s x)) ∧
      PacketRank_d pairs w A U K D Q s r ∧
      (∀ x, M.mem x Q → M.MemberSubset s x → ∃ r, PacketRank_d pairs w A U K D Q x r) ∧
      ∀ a Y u, Entry_d M a Y F → Fseq_end_d pairs w u s a →
        ∀ x, M.MemberSubset u x → (M.mem x Q ↔ M.mem x Y) := by
  have good' a Y (ay : Entry_d M a Y F) :
      ∃ u, Fseq_end_d pairs w u s a ∧ Tree_d (M := M) S Y ∧ M.MemberSubset Y T ∧
        M.mem u Y ∧ ∀ x, M.mem x Y → M.MemberSubset x u ∨ M.MemberSubset u x := by
    obtain_dep ⟨u,ext,sub,b⟩ := good a Y ay
    exact ⟨u,ext,b.1,sub,b.2.1,fun x hx => (b.2.2.1 x hx).2⟩
  obtain_dep ⟨Q,qt,sub,sq,mem,immediate,desc⟩ :=
    native_graft Z space tree hs nonempty fn good'
  have newR : PacketSuccRow_d pairs w D Q s R := by
    intro a
    constructor
    · intro ha
      obtain_dep ⟨Y,_,ay⟩ := fn.2.2 a ha
      obtain_dep ⟨u,ext,_,b⟩ := good a Y ay
      exact ⟨subD a ha,u,(immediate a u ext).mpr ha,ext⟩
    · rintro ⟨_,u,uq,ext⟩
      exact (immediate a u ext).mp uq
  have rootRank : PacketRank_d pairs w A U K D Q s r :=
    ⟨i,hi,fs,k,ik,R,newR,card,rich⟩
  refine ⟨Q,qt,sub,sq,mem,?_,rootRank,?_,desc⟩
  · intro x hx
    obtain_dep ⟨a,Y,ay,xy⟩ := (mem x).mp hx
    obtain_dep ⟨u,ext,_,b⟩ := good a Y ay
    obtain ⟨valid,cmp⟩ := b.2.2.1 x xy
    refine ⟨valid,?_⟩
    have su := Fseq_end_d.subset_l pairs ext
    rcases cmp with xu | ux
    · exact native_prefix_compare Z hw space (qt.1 x hx) (tree.1 s hs)
        (b.1.1 u b.2.1) xu su
    exact Or.inr (fun p hp => ux p (su p hp))
  · intro x xq sx
    by_cases xs : M.MemberSubset x s
    · have eq := Z.1.eq_of_same_members x s (fun p => ⟨xs p,sx p⟩)
      subst x
      exact ⟨r,rootRank⟩
    obtain_dep ⟨a,Y,ay,xy⟩ := (mem x).mp xq
    obtain_dep ⟨u,ext,_,b⟩ := good a Y ay
    have ux := native_child_contains Z hw space (qt.1 x xq) ext xs (b.2.2.1 x xy).2
    obtain_dep ⟨r',rank⟩ := b.2.2.2.1 x xy ux
    exact ⟨r',packet_rank_of_desc_equal Z (fun v xv => (desc a Y u ay ext v
      (fun p hp => xv p (ux p hp))).symm) rank⟩

#print axioms packet_rank_of_desc_equal
#print axioms native_graft_rank
end Formalizations.MeetingMADNegativeInner
