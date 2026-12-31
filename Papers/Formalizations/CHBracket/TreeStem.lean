import Formalizations.CHBracket.TreeDisagreement
import Formalizations.CHBracket.TreeNearest

/-! # The canonical first split of a perfect binary tree -/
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
set_predicate Stem_d / treeStem_m (w B p s) in S using I :=
  ⟪protectedSplit_sat_l(w,B,p,s) ∧
    ∀ u, protectedSplit_sat_l(w,B,p,u) → u ⊆ s → Formula.satisfies_extensionalEq_iff_eq(u,s)⟫

include Z

theoremₛ stem (hw : S.IsOmega w) (f : perfect p) :
    ∃ s, Stem_d pairs w B p s := by
  obtain ⟨t,ht,e⟩ := f.2.2.2.1
  obtain ⟨s,_,sp,min⟩ := nearest Z hw f ht
  exact ⟨s,sp,fun _ h k => (min _ h k).resolve_right (fun no => no (fun i a => (e i a).elim))⟩

theoremₛ prefix_diff (hw : S.IsOmega w) (f : perfect p) (hs : S.mem s p) (ht : S.mem t p)
    (no : ¬ Miller.Cone_d S s t) : ∃ u, Split_d pairs w B p u ∧
      S.MemberSubset u s ∧ S.MemberSubset u t := by
  have space := f.2.1
  have tree := f.2.2.1
  obtain ⟨i,hi,⟨a,b,e,d,ne⟩,c⟩ := disagree Z hw space (tree.1 _ hs) (tree.1 _ ht) no
  obtain ⟨n,hn,fs⟩ := (space _).mp (tree.1 _ hs)
  obtain ⟨m,hm,ft⟩ := (space _).mp (tree.1 _ ht)
  have o := hw.isOrdinal kp
  obtain ⟨u,xu,g,us⟩ := BinaryTree.cut Z space hi fs
    ((o.mem hn).transitive.memberSubset (fs.input_mem_of_pairMember e))
  have ut := agree Z g ft us ((o.mem hm).transitive.memberSubset (ft.input_mem_of_pairMember d)) c
  refine ⟨u,⟨tree.2 _ hs _ xu us,?_⟩,us,ut⟩
  intro j hj
  rcases digits_exhaust Z f.1 (fs.output_mem_of_pairMember e) (ft.output_mem_of_pairMember d)
      ne hj with rfl | rfl
  · obtain ⟨v,m,h,_⟩ := child Z hw f hs hi g us e
    exact ⟨v,m,h⟩
  obtain ⟨v,m,h,_⟩ := child Z hw f ht hi g ut d
  exact ⟨v,m,h⟩

theoremₛ stem_cone (hw : S.IsOmega w) (f : perfect p) (j : Stem_d pairs w B p s)
    (ht : S.mem t p) : Miller.Cone_d S s t := by
  by_contra no
  obtain ⟨u,a,b,c⟩ := prefix_diff Z hw f j.1.1 ht no
  exact no (.inr (j.2 _ a b ▸ c))

theoremₛ stem_unique (hw : S.IsOmega w) (f : perfect p)
    (a : Stem_d pairs w B p s) (b : Stem_d pairs w B p t) : s = t := by
  rcases stem_cone Z hw f a b.1.1 with k|k
  · exact (a.2 _ b.1 k).symm
  exact b.2 _ a.1 k

theoremₛ stem_branch (hw : S.IsOmega w) (f : perfect p) (j : Stem_d pairs w B p s)
    (g : Split_d pairs w B p t) (ne : t ≠ s) :
    ∃ a v, S.mem a B ∧ S.mem v p ∧ Fseq_end_d pairs w v s a ∧ S.MemberSubset v t := by
  have st := (stem_cone Z hw f j g.1).resolve_left fun ts => ne (j.2 _ g ts)
  have space := f.2.1
  have tree := f.2.2.1
  obtain ⟨n,hn,fs⟩ := (space _).mp (tree.1 _ j.1.1)
  obtain ⟨m,hm,ft⟩ := (space _).mp (tree.1 _ g.1)
  have lt : S.mem n m := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hm with rfl | l | l
    · exact (ne (same_height Z hw space (tree.1 _ j.1.1) (tree.1 _ g.1)
        (BinaryTree.length Z hw hn fs) (BinaryTree.length Z hw hm ft) st).symm).elim
    · exact l
    exact (KP.mem_irrefl_d kp m (shorter Z (BinaryTree.length Z hw hn fs)
      (BinaryTree.length Z hw hm ft) st _ l)).elim
  obtain ⟨a,ha,e⟩ := ft.2.2 _ lt
  obtain ⟨v,hv,d,l⟩ := child Z hw f g.1 hn fs st e
  exact ⟨a,v,ha,hv,d,l⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
