import Formalizations.CHBracket.TreeProtection

/-!
# A nearest split above any node

We minimize the length inside the model's omega. Every proper splitting
ancestor of the chosen node is then strictly shorter than the starting
node.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Nearest_d / nearestSplit_m (w B p t s) in S using I :=
  ⟪t ⊆ s ∧ protectedSplit_sat_l(w,B,p,s) ∧
    ∀ u, protectedSplit_sat_l(w,B,p,u) → u ⊆ s →
      Formula.satisfies_extensionalEq_iff_eq(u,s) ∨ ¬ t ⊆ u⟫

include Z

theoremₛ nearest (hw : S.IsOmega w) (f : perfect p) (ht : S.mem t p) :
    ∃ s, Nearest_d pairs w B p t s := by
  obtainₛ L,hL := ⟪i ∈ w | ∃ s ∈ p, t ⊆ s ∧ protectedSplit_sat_l(w,B,p,s) ∧
    Formula.satisfies_isSequenceOfLength_iff(s,i)⟫ using pairs
  have space := f.2.1
  have sub := f.2.2.1.1
  have ex : ∃ i, S.mem i L := by
    obtain ⟨v,hv,tv,sp⟩ := f.2.2.2.2 _ ht
    obtain ⟨n,hn,g⟩ := (space v).mp (sub _ hv)
    exact ⟨n,(hL _).mpr ⟨hn,v,hv,tv,⟨hv,sp⟩,BinaryTree.length Z hw hn g⟩⟩
  obtain ⟨i,m,least⟩ := (hw.isOrdinal kp).wellOrder.least L (fun _ e => ((hL _).mp e).1) ex
  obtain ⟨_,s,hs,ts,sp,ls⟩ := (hL _).mp m
  refine ⟨s,ts,sp,?_⟩
  intro u hu us
  apply or_iff_not_imp_right.mpr
  intro no
  have tu := Classical.not_not.mp no
  obtain ⟨j,hj,g⟩ := (space u).mp (sub _ hu.1)
  have lu := BinaryTree.length Z hw hj g
  have ij : S.MemberSubset i j := (least j ((hL _).mpr ⟨hj,u,hu.1,tu,hu,lu⟩)).elim
    (fun e _ k => (e _).mp k) ((hw.isOrdinal kp).mem hj).transitive.memberSubset
  have su := BinaryTree.initial Z hw space (sub _ hs) (sub _ hu.1) ls lu ij (.inr us)
  exact Z.1.eq_of_same_members _ _ (fun _ => ⟨us _,su _⟩)

theoremₛ prior_length (hw : S.IsOmega w) (f : perfect p) (ht : S.mem t p)
    (k : Nearest_d pairs w B p t s) (l : len t n)
    (h : Split_d pairs w B p u) (us : S.MemberSubset u s) (ne : u ≠ s) :
    ∃ i, S.mem i n ∧ len u i := by
  have space := f.2.1
  have sub := f.2.2.1.1
  have hn := (at_length Z hw space (sub _ ht) l).1
  obtain ⟨i,hi,g⟩ := (space u).mp (sub _ h.1)
  have lu := BinaryTree.length Z hw hi g
  have comp := BinaryTree.comparable Z hw space (sub _ ht) (sub _ h.1) (sub _ k.2.1.1) k.1 us
  have no := (k.2.2 u h us).resolve_left ne
  refine ⟨i,?_,lu⟩
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hn with rfl | m | m
  · exact (no (BinaryTree.initial Z hw space (sub _ ht) (sub _ h.1) l lu (fun _ a => a) comp)).elim
  · exact m
  exact (no (BinaryTree.initial Z hw space (sub _ ht) (sub _ h.1) l lu
    (((hw.isOrdinal kp).mem hi).transitive.memberSubset m) comp)).elim

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
