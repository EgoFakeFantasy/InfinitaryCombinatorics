import Formalizations.CHBracket.ArrayHistories

/-!
# Height bounds on the first split of a Sacks tree

A tree has height at least n here if every splitting node already
has a digit at each position below n. The bound increases on either
canonical side. No perfect tree satisfies all the bounds.

Haoxuan Ye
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

set_predicate High_d / treeHigh_m (w B n p) in S using I :=
  ⟪∀ t, protectedSplit_sat_l(w,B,p,t) → ∀ i ∈ n, ∃ a, entry_sat_l(i,a,t)⟫

set_predicate Tall_d / treeTall_m (n p) in S using I :=
  ⟪∃ w B, Formula.satisfies_isOmega_iff(w) ∧ BinaryTree.two_sat_l(B) ∧ High_d(w,B,n,p)⟫

end

theorem high_sub {I : kpair_convention_l.Interpretation S}
    (h : High_d I w B n p) (qp : S.MemberSubset q p) : High_d I w B n q :=
  fun _ d => h _ (grow qp d)

include Z

theoremₛ tall_at (hw : S.IsOmega w) (f : perfect p) :
    Tall_d pairs n p ↔ High_d pairs w B n p := by
  refine ⟨?_,fun j => ⟨w,B,hw,f.1,j⟩⟩
  rintro ⟨u,H,hu,h,j⟩
  obtain rfl := Structure.IsOmega.eq_l Z.1 hu hw
  obtain rfl := BinaryTree.two_unique Z h f.1
  exact j

theoremₛ short (hw : S.IsOmega w) (f : perfect p) :
    ∃ n, S.mem n w ∧ ¬ Tall_d pairs n p := by
  obtain ⟨s,h⟩ := stem Z hw f
  obtain ⟨m,hm,g⟩ := (f.2.1 _).mp (f.2.2.1.1 _ h.1.1)
  obtain ⟨n,sc,hn⟩ := hw.1.2 _ hm
  refine ⟨n,hn,?_⟩
  intro high
  obtain ⟨_,e⟩ := (tall_at Z hw f).mp high _ h.1 _ sc.predecessor_mem
  exact KP.mem_irrefl_d kp _ (g.input_mem_of_pairMember e)

theoremₛ high_side (hw : S.IsOmega w) (f : perfect p) (hn : S.mem n w)
    (sc : S.SuccessorOf m n) (k : Stem_d pairs w B p s)
    (d : Side_d pairs w p s a q) (h : High_d pairs w B n p) :
    High_d pairs w B m q := by
  intro t ht i im
  have sp := grow (side_sub d) ht
  rcases Cuts.Arrays.succ_mem Z sc im with e|rfl
  · exact h _ sp _ e
  obtain ⟨b,v,_,_,e,vt⟩ := stem_branch Z hw f k sp (fun e => no_stem Z f d (e ▸ ht))
  obtain ⟨_,l,g⟩ := e
  obtain ⟨r,hr,l'⟩ := (f.2.1 _).mp (f.2.2.1.1 _ k.1.1)
  obtain rfl := Structure.IsSequenceOfLength.length_eq Z.1 g.prefix_sequence.2
    (BinaryTree.length Z hw hr l')
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hr with eq|il|li
  · subst i
    exact ⟨_,promote vt g.last_value⟩
  · obtain ⟨z,_,u⟩ := l'.2.2 _ il
    exact ⟨z,promote vt (promote (Fseq_end_d.subset_l pairs ⟨_,_,g⟩) u)⟩
  obtain ⟨_,u⟩ := h _ k.1 _ li
  exact (KP.mem_irrefl_d kp _ (l'.input_mem_of_pairMember u)).elim

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
