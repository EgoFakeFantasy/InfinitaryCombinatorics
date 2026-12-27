import Formalizations.CHBracket.TreeReunion

/-! # Splitting ancestors in a single side -/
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

include Z

theoremₛ no_mid (e : Fseq_end_d pairs w v s a) (uv : S.MemberSubset u v)
    (su : S.MemberSubset s u) (ne : u ≠ s) : S.MemberSubset v u := by
  obtain ⟨_,n,h⟩ := e
  have fs := h.prefix_sequence.2
  have fv := h.source.2.2.1
  have last : Entry_d S n a u := by
    by_contra l
    apply ne
    refine Z.1.eq_of_same_members _ _ (fun i => ⟨fun hi => ?_,su i⟩)
    obtain ⟨j,b,f⟩ := fv.1 _ (uv _ hi)
    rcases (Fseq_end_d.entries_l pairs Z.1 ⟨_,_,h⟩ fs.2.2 _ _).mp ⟨i,f,uv _ hi⟩ with k|⟨rfl,rfl⟩
    · obtain ⟨c,g,t⟩ := k
      exact kpair_unique_l S Z.1 g f ▸ t
    exact (l ⟨i,f,hi⟩).elim
  apply entry_subset Z fv
  intro i b k
  rcases (Fseq_end_d.entries_l pairs Z.1 ⟨_,_,h⟩ fs.2.2 _ _).mp k with g|⟨rfl,rfl⟩
  · exact promote su g
  exact last

theoremₛ no_stem (f : perfect p) (d : Side_d pairs w p s a q) :
    ¬ Split_d pairs w B q s := by
  obtain ⟨o,i,_,_,ne,ho,hi,_⟩ := binary Z f.1
  obtain ⟨b,hb,m⟩ : ∃ b, S.mem b B ∧ a ≠ b := by
    by_cases e : a = o
    · exact ⟨i,hi,e ▸ ne⟩
    exact ⟨o,ho,e⟩
  intro h
  obtain ⟨v,_,e,c⟩ := d
  obtain ⟨x,hx,k⟩ := h.2 b hb
  exact distinct Z e k m (((c _).mp hx).2)

theoremₛ side_branch (hw : S.IsOmega w) (f : perfect p)
    (j : Stem_d pairs w B p s) (hv : S.mem v p) (e : Fseq_end_d pairs w v s a)
    (k : Cone_d (S := S) p v q) (hu : Split_d pairs w B p u)
    (ne : u ≠ s) (ut : S.MemberSubset u t) (ht : S.mem t q) : S.MemberSubset v u := by
  have su := (stem_cone Z hw f j hu.1).resolve_left fun m => ne (j.2 _ hu m)
  obtain ⟨tp,tv⟩ := (k _).mp ht
  rcases tv with tv | vt
  · exact no_mid Z e (fun _ h => tv _ (ut _ h)) su ne
  have h := f.2.2.1
  have vp := h.1 _ hv
  rcases BinaryTree.comparable Z hw f.2.1 (h.1 _ hu.1) vp (h.1 _ tp) ut vt with uv | vu
  · exact no_mid Z e uv su ne
  exact vu

theoremₛ in_side (k : Cone_d (S := S) p v q) (hu : Split_d pairs w B p u)
    (vu : S.MemberSubset v u) : Split_d pairs w B q u := by
  refine ⟨(k _).mpr ⟨hu.1,.inr vu⟩,?_⟩
  intro b hb
  obtain ⟨x,hx,e⟩ := hu.2 _ hb
  exact ⟨x,(k _).mpr ⟨hx,.inr (fun _ h => Fseq_end_d.subset_l pairs e _ (vu _ h))⟩,e⟩

theoremₛ side_count (hw : S.IsOmega w) (f : perfect p) (j : Stem_d pairs w B p s)
    (l : Side_d pairs w p s a q) (ht : S.mem t q) (d : S.SuccessorOf n m)
    (c : Count_d pairs w B m q t) : Count_d pairs w B n p t := by
  obtain ⟨v,hv,e,k⟩ := l
  refine add_one Z d s ?_ c
  intro u hu ut
  by_cases eq : u = s
  · exact .inl eq
  exact .inr (in_side Z k hu (side_branch Z hw f j hv e k hu eq ut ht))

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
