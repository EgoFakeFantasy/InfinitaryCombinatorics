import Formalizations.CHBracket.TreeProtection

/-!
# Removing one label when descending through a split

The path to a protected node includes the old stem. On a single side
the stem no longer splits. Its label is available for the value of the
last label, even if the original labelling was not injective.
-/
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

set_predicate Shift_d / shiftLabel_m (F i m j u) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ entry_sat_l(m,u,F)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ entry_sat_l(j,u,F))⟫

include Z

theoremₛ drop_one (d : S.SuccessorOf n m) (qp : S.MemberSubset q p)
    (sp : Split_d pairs w B p s) (st : S.MemberSubset s t)
    (no : ¬ Split_d pairs w B q s) (small : Count_d pairs w B n p t) :
    Count_d pairs w B m q t := by
  obtain ⟨F,f,c⟩ := small
  obtain ⟨i,hi,e⟩ := c s sp st
  obtain ⟨D,hD⟩ := KP.kprod_exists_l kp m q
  obtainₛ G,hG := ⟪z ∈ D | ∃ j u, kpair_sat_l(z,j,u) ∧ shiftLabel_sat_l(F,i,m,j,u)⟫
  have g := cut_table kp (R := Shift_d (S := S) F i m) hD hG
  refine ⟨G,?_,?_⟩
  · intro j a b v w
    rcases ((g.2 _ _).mp v).2.2 with ⟨u,h⟩|⟨u,h⟩ <;>
      rcases ((g.2 _ _).mp w).2.2 with ⟨k,l⟩|⟨k,l⟩
    · exact f _ _ _ h l
    · exact (k u).elim
    · exact (u k).elim
    exact f _ _ _ h l
  intro u hu ut
  obtain ⟨j,hj,l⟩ := c _ (grow qp hu) ut
  have ne : j ≠ i := by
    intro eq
    subst j
    exact no (f _ _ _ l e ▸ hu)
  rcases (d _).mp hj with k | k
  · exact ⟨j,k,(g.2 _ _).mpr ⟨k,hu.1,.inr ⟨ne,l⟩⟩⟩
  have eq := Z.1.eq_of_same_members _ _ k
  subst j
  have im := ((d _).mp hi).resolve_right fun r => ne (Z.1.eq_of_same_members _ _ r).symm
  exact ⟨i,im,(g.2 _ _).mpr ⟨im,hu.1,.inl ⟨rfl,l⟩⟩⟩

set_predicate Add_d / addLabel_m (F m s j u) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,m) ∧ Formula.satisfies_extensionalEq_iff_eq(u,s)) ∨
    (j ∈ m ∧ entry_sat_l(j,u,F))⟫

theoremₛ add_one (d : S.SuccessorOf n m) (s : S.Domain)
    (more : ∀ u, Split_d pairs w B p u → S.MemberSubset u t → u = s ∨ Split_d pairs w B q u)
    (small : Count_d pairs w B m q t) : Count_d pairs w B n p t := by
  obtain ⟨F,f,c⟩ := small
  obtain ⟨D,hD⟩ := KP.kprod_exists_l kp n p
  obtainₛ G,hG := ⟪z ∈ D | ∃ j u, kpair_sat_l(z,j,u) ∧ addLabel_sat_l(F,m,s,j,u)⟫
  have g := cut_table kp (R := Add_d (S := S) F m s) hD hG
  refine ⟨G,?_,?_⟩
  · intro j a b v w
    rcases ((g.2 _ _).mp v).2.2 with ⟨u,h⟩|⟨u,h⟩ <;>
      rcases ((g.2 _ _).mp w).2.2 with ⟨k,l⟩|⟨k,l⟩
    · exact h.trans l.symm
    · exact (KP.mem_irrefl_d kp m (u ▸ k)).elim
    · exact (KP.mem_irrefl_d kp m (k ▸ u)).elim
    exact f _ _ _ h l
  intro u hu ut
  rcases more _ hu ut with eq | a
  · exact ⟨m,d.predecessor_mem,(g.2 _ _).mpr ⟨d.predecessor_mem,hu.1,.inl ⟨rfl,eq⟩⟩⟩
  obtain ⟨j,hj,l⟩ := c _ a ut
  have e := (d _).mpr (.inl hj)
  exact ⟨j,e,(g.2 _ _).mpr ⟨e,hu.1,.inr ⟨hj,l⟩⟩⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
