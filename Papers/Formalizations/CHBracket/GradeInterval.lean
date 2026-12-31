import Formalizations.CHBracket.TreeProtection

/-!
# Preservation passes to intermediate trees

For a split in the intermediate tree, a first missing splitting ancestor
in the large tree would fit into the same budget. Reassign the label
of the split to that ancestor. This avoids induction over external naturals.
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

set_predicate Redirect_d / redirectSplit_m (F i s j u) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ Formula.satisfies_extensionalEq_iff_eq(u,s)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) ∧ rd_entry0_sat_l(j,u,F))⟫

include Z

theoremₛ move_label (ts : S.MemberSubset t s)
    (hs : Split_d pairs w B q s) (small : Count_d pairs w B m q s)
    (prior : ∀ u, Split_d pairs w B p u → S.MemberSubset u t →
      u ≠ t → Split_d pairs w B q u) : Count_d pairs w B m p t := by
  obtain ⟨F,f,c⟩ := small
  obtain ⟨i,hi,e⟩ := c _ hs (fun _ h => h)
  obtain ⟨D,d⟩ := KP.kprod_exists_l kp m p
  obtainₛ G,g := ⟪z ∈ D | ∃ j u, kpair0_sat_l(z,j,u) ∧ redirectSplit_sat_l(F,i,t,j,u)⟫
  have v := cut_table kp (R := Redirect_d (S := S) F i t) d g
  refine ⟨G,?_,?_⟩
  · intro j a b x y
    rcases ((v.2 _ _).mp x).2.2 with ⟨r,h⟩|⟨r,h⟩ <;>
      rcases ((v.2 _ _).mp y).2.2 with ⟨u,l⟩|⟨u,l⟩
    · exact h.trans l.symm
    · exact (u r).elim
    · exact (r u).elim
    exact f _ _ _ h l
  intro u hu ut
  by_cases eq : u = t
  · exact ⟨i,hi,(v.2 _ _).mpr ⟨hi,hu.1,.inl ⟨rfl,eq⟩⟩⟩
  obtain ⟨j,hj,a⟩ := c _ (prior _ hu ut eq) (fun _ l => ts _ (ut _ l))
  refine ⟨j,hj,(v.2 _ _).mpr ⟨hj,hu.1,.inr ⟨?_,a⟩⟩⟩
  intro b
  subst j
  obtain rfl := f _ _ _ a e
  exact eq (Z.1.eq_of_same_members _ _ (fun _ => ⟨ut _,ts _⟩))

theoremₛ recover_count (hw : S.IsOmega w) (f : perfect p) (keep : Keeps_d pairs w B m p q)
    (hs : Split_d pairs w B q s) (small : Count_d pairs w B m q s) :
    Count_d pairs w B m p s := by
  have space := f.2.1
  have sub := f.2.2.1.1
  obtainₛ L,hL := ⟪i ∈ w | ∃ t ∈ p, t ⊆ s ∧ protectedSplit_sat_l(w,B,p,t) ∧
    ¬ protectedSplit_sat_l(w,B,q,t) ∧ Formula.satisfies_isSequenceOfLength_iff(t,i)⟫ using pairs
  by_cases ex : ∃ i, S.mem i L
  · obtain ⟨i,m',least⟩ := (hw.isOrdinal kp).wellOrder.least L (fun _ e => ((hL _).mp e).1) ex
    obtain ⟨_,t,ht,ts,sp,no,lt'⟩ := (hL _).mp m'
    apply False.elim
    apply no
    apply keep.2 _ sp
    refine move_label Z ts hs small ?_
    intro u hu ut ne
    by_contra off
    obtain ⟨j,hj,g⟩ := (space u).mp (sub _ hu.1)
    have lu := BinaryTree.length Z hw hj g
    have ij : S.MemberSubset i j := (least j ((hL _).mpr
      ⟨hj,u,hu.1,fun _ a => ts _ (ut _ a),hu,off,lu⟩)).elim
      (fun e _ k => (e _).mp k) ((hw.isOrdinal kp).mem hj).transitive.memberSubset
    have tu := BinaryTree.initial Z hw space (sub _ ht) (sub _ hu.1) lt' lu ij (.inr ut)
    exact ne (Z.1.eq_of_same_members _ _ (fun _ => ⟨ut _,tu _⟩))
  obtain ⟨F,h,l⟩ := small
  refine ⟨F,h,?_⟩
  intro t ht ts
  apply l t _ ts
  by_contra no
  obtain ⟨i,hi,g⟩ := (space t).mp (sub _ ht.1)
  exact ex ⟨i,(hL _).mpr ⟨hi,t,ht.1,ts,ht,no,BinaryTree.length Z hw hi g⟩⟩

theoremₛ interval (hw : S.IsOmega w) (f : perfect p) (keep : Keeps_d pairs w B m p r)
    (qp : S.MemberSubset q p) (rq : S.MemberSubset r q) :
    Keeps_d pairs w B m p q ∧ Keeps_d pairs w B m q r := by
  have h : Keeps_d pairs w B m p q := ⟨qp,fun _ a c => grow rq (keep.2 _ a c)⟩
  exact ⟨h,rq,fun _ a c => keep.2 _ (grow qp a) (recover_count Z hw f h a c)⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
