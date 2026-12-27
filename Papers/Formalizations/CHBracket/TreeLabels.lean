import Formalizations.CHBracket.TreeNearest

/-! # Protecting a nearest split by its starting height plus one -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Protected
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
variable {o h l M N₀ X₀ n' m' p' q' s' t' x' y' a' b' : S.Domain}
local_alias "perfect" => BinaryTree.Perfect_d pairs w B X
local_alias "treeOrder" => BinaryTree.Order pairs w B X A T false
local_alias "len" => S.IsSequenceOfLength pairs

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Label_d / splitLabel_m (s n i u) in S using I :=
  ⟪(i ∈ n ∧ u ⊆ s ∧ Formula.satisfies_isSequenceOfLength_iff(u,i)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,n) ∧ Formula.satisfies_extensionalEq_iff_eq(u,s))⟫

include Z

theoremₛ labelled (hw : S.IsOmega w) (f : perfect p) (ht : S.mem t p)
    (k : Nearest_d pairs w B p t s) (l : len t n) (d : S.SuccessorOf m n) :
    Count_d pairs w B m p s := by
  obtain ⟨P,hP⟩ := KP.kprod_exists_l kp m p
  obtainₛ F,hF := ⟪v ∈ P | ∃ i u, kpair_sat_l(v,i,u) ∧ splitLabel_sat_l(s,n,i,u)⟫ using pairs
  have tab := cut_table kp (R := Label_d pairs s n) hP hF
  have sub := f.2.2.1.1
  refine ⟨F,?_,?_⟩
  · intro i a b x y
    obtain ⟨_,ha,e⟩ := (tab.2 _ _).mp x
    obtain ⟨_,hb,j⟩ := (tab.2 _ _).mp y
    rcases e with ⟨i',a',la⟩ | ⟨rfl,rfl⟩ <;> rcases j with ⟨j',b',lb⟩ | ⟨c,rfl⟩
    · exact same_on_cone Z hw f.2.1 (sub _ ha) (sub _ hb) la lb
        (BinaryTree.comparable Z hw f.2.1 (sub _ ha) (sub _ hb) (sub _ k.2.1.1) a' b')
    · exact (KP.mem_irrefl_d kp n (c ▸ i')).elim
    · exact (KP.mem_irrefl_d kp _ j').elim
    · rfl
  intro u hu us
  by_cases e : u = s
  · exact ⟨n,d.predecessor_mem,(tab.2 _ _).mpr ⟨d.predecessor_mem,hu.1,.inr ⟨rfl,e⟩⟩⟩
  obtain ⟨i,m',g⟩ := prior_length Z hw f ht k l hu us e
  have im := (d i).mpr (.inl m')
  exact ⟨i,im,(tab.2 _ _).mpr ⟨im,hu.1,.inl ⟨m',us,g⟩⟩⟩

theoremₛ protect (hw : S.IsOmega w) (f : perfect p) (ht : S.mem t p)
    (l : len t n) (d : S.SuccessorOf m n) :
    ∃ s, S.MemberSubset t s ∧ Split_d pairs w B p s ∧
      ∀ q, Keeps_d pairs w B m p q → Split_d pairs w B q s := by
  obtain ⟨s,k⟩ := nearest Z hw f ht
  exact ⟨s,k.1,k.2.1,fun _ g => g.2 _ k.2.1 (labelled Z hw f ht k l d)⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
