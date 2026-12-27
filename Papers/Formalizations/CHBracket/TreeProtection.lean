import Formalizations.CHBracket.TreeBranches

/-!
# Finite protection in a perfect tree

A split is protected at grade m if m labels cover all split nodes
on the path to it, including the node itself. The labelling need only
be a partial function. Thus the same certificate works in subtrees
and at larger grades. All labels and certificates are internal sets.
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

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Split_d / protectedSplit_m (w B p s) in S using I :=
  ⟪s ∈ p ∧ ∀ a ∈ B, ∃ v ∈ p, fseq_end_sat_l(w,v,s,a)⟫

set_predicate Count_d / protectedCount_m (w B m p s) in S using I :=
  ⟪∃ F, (∀ i x y, entry_sat_l(i,x,F) → entry_sat_l(i,y,F) →
    Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ t, Split_d(w,B,p,t) → t ⊆ s → ∃ i ∈ m, entry_sat_l(i,t,F))⟫

set_predicate Keeps_d / protectedKeeps_m (w B m p q) in S using I :=
  ⟪q ⊆ p ∧ ∀ s, Split_d(w,B,p,s) → Count_d(w,B,m,p,s) → Split_d(w,B,q,s)⟫

end

variable {I : kpair_convention_l.Interpretation S}

theorem grow (pq : S.MemberSubset p q) (h : Split_d I w B p s) :
    Split_d I w B q s := by
  refine ⟨pq _ h.1,?_⟩
  intro a ha
  obtain ⟨x,hx,e⟩ := h.2 _ ha
  exact ⟨x,pq _ hx,e⟩

theorem inherit_count (qp : S.MemberSubset q p) (sub : S.MemberSubset m n)
    (h : Count_d I w B m p s) : Count_d I w B n q s := by
  obtain ⟨F,f,c⟩ := h
  refine ⟨F,f,?_⟩
  intro t ht ts
  obtain ⟨i,l,e⟩ := c _ (grow qp ht) ts
  exact ⟨i,sub _ l,e⟩

theorem refl (I : kpair_convention_l.Interpretation S) (w B n p) : Keeps_d I w B n p p :=
  ⟨fun _ m => m,fun _ a _ => a⟩

theorem trans (a : Keeps_d I w B n p q) (b : Keeps_d I w B n q r) : Keeps_d I w B n p r :=
  ⟨fun _ h => a.1 _ (b.1 _ h),fun _ h t =>
    b.2 _ (a.2 _ h t) (inherit_count a.1 (fun _ m => m) t)⟩

theorem weaken (sub : S.MemberSubset m n) (f : Keeps_d I w B n p q) : Keeps_d I w B m p q :=
  ⟨f.1,fun _ h t => f.2 _ h (inherit_count (fun _ k => k) sub t)⟩

theorem zero (I : kpair_convention_l.Interpretation S) (w B)
    (empty : ∀ x, ¬ S.mem x o) (sub : S.MemberSubset q p) : Keeps_d I w B o p q := by
  refine ⟨sub,?_⟩
  rintro s hs ⟨_,_,c⟩
  obtain ⟨i,m,_⟩ := c _ hs (fun _ h => h)
  exact (empty _ m).elim

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
