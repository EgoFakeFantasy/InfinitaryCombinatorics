import Formalizations.CHBracket.TreePath

/-! # Splitting removes one grade of protection -/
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

theoremₛ count_stem (d : S.SuccessorOf n m) (j : Stem_d pairs w B p s) :
    Count_d pairs w B n p s := by
  obtain ⟨u,h⟩ := (kp_pair_l kp).total m s
  obtain ⟨F,f⟩ := KP.exists_pair kp u u
  have get {i x} (e : Entry_d S i x F) : x = s := by
    obtain ⟨v,a,b⟩ := e
    have eq := ((f _).mp b).elim id id
    subst v
    exact (kpair_injective_l S a h).2
  refine ⟨F,fun _ _ _ e g => (get e).trans (get g).symm,?_⟩
  intro t ht ts
  have e := j.2 _ ht ts
  subst t
  exact ⟨m,d.predecessor_mem,u,h,(f _).mpr (.inl rfl)⟩

theoremₛ keep_stem (d : S.SuccessorOf n m) (j : Stem_d pairs w B p s)
    (h : Keeps_d pairs w B n p q) : Stem_d pairs w B q s :=
  ⟨h.2 _ j.1 (count_stem Z d j),fun _ a => j.2 _ (grow h.1 a)⟩

theoremₛ keep_side (hw : S.IsOmega w) (f : perfect p) (d : S.SuccessorOf n m)
    (j : Stem_d pairs w B p s) (h : Keeps_d pairs w B n p z)
    (l : Side_d pairs w p s a q) (k : Side_d pairs w z s a x) :
    Keeps_d pairs w B m q x := by
  obtain ⟨v,hv,e,c⟩ := l
  obtain ⟨u,_,g,r⟩ := k
  have eq := fseq_end_rebuild_l pairs Z.1 e g
  subst u
  have t : Side_d pairs w p s a q := ⟨v,hv,e,c⟩
  refine ⟨fun i a => (c _).mpr ⟨h.1 _ ((r _).mp a).1,((r _).mp a).2⟩,?_⟩
  intro i hi small
  have ip := grow (side_sub t) hi
  have iz := h.2 i ip (side_count Z hw f j t hi.1 d small)
  have ne : i ≠ s := fun eq => no_stem Z f t (eq ▸ hi)
  exact in_side Z r iz (side_branch Z hw f j hv e c ip ne (fun _ a => a) hi.1)

theoremₛ descend (hw : S.IsOmega w) (f : perfect p) (g : perfect z)
    (d : S.SuccessorOf n m) (left : Pair_d pairs w B p q r) (right : Pair_d pairs w B z x y)
    (h : Keeps_d pairs w B n p z) : Keeps_d pairs w B m q x ∧ Keeps_d pairs w B m r y := by
  obtain ⟨s,a,b,j,ha,hb,e,ne,l,k⟩ := left
  obtain ⟨t,u,v,j',_,hv,e',ne',l',k'⟩ := right
  have eq := stem_unique Z hw g (keep_stem Z d j h) j'
  subst t
  have eq := Z.1.eq_of_same_members a u (fun i => ⟨fun h => (e _ h).elim,fun h => (e' _ h).elim⟩)
  subst u
  have eq := (digits_exhaust Z f.1 ha hb ne hv).resolve_left (Ne.symm ne')
  subst v
  exact ⟨keep_side Z hw f d j h l l',keep_side Z hw f d j h k k'⟩

theoremₛ ascend (hw : S.IsOmega w) (f : perfect p)
    (g : perfect x) (h : perfect y) (d : S.SuccessorOf n m)
    (j : Pair_d pairs w B p q r)
    (l : Keeps_d pairs w B m q x) (k : Keeps_d pairs w B m r y)
    (u : ∀ i, S.mem i z ↔ S.mem i x ∨ S.mem i y) :
    Pair_d pairs w B z x y ∧ Keeps_d pairs w B n p z := by
  have j' := reunion Z hw f g h j l.1 k.1 u
  have vp := cover Z hw f j
  refine ⟨j',fun i e => (vp _).mpr (((u _).mp e).imp (l.1 i) (k.1 i)),?_⟩
  obtain ⟨s,a,b,stem,ha,hb,_,ne,side₀,side₁⟩ := j
  intro t ht c
  by_cases e : t = s
  · subst t
    obtain ⟨v,hv,xv,fv⟩ := side₀
    obtain ⟨w',hw',yw,fw⟩ := side₁
    have vx := contained Z hw f g fv hv l.1
    have wy := contained Z hw f h fw hw' k.1
    have sx := g.2.2.1.2 _ vx _ (f.2.2.1.1 _ ht.1) (Fseq_end_d.subset_l pairs xv)
    refine ⟨(u _).mpr (.inl sx),?_⟩
    intro i hi
    rcases digits_exhaust Z f.1 ha hb ne hi with rfl|rfl
    · exact ⟨v,(u _).mpr (.inl vx),xv⟩
    exact ⟨w',(u _).mpr (.inr wy),yw⟩
  obtain ⟨v,w',hv,_,end',wt⟩ := stem_branch Z hw f stem ht e
  have st := fun i m => wt i (Fseq_end_d.subset_l pairs end' i m)
  rcases digits_exhaust Z f.1 ha hb ne hv with rfl|rfl
  · obtain ⟨w'',_,y',r'⟩ := id side₀
    have eq := fseq_end_rebuild_l pairs Z.1 end' y'
    subst w''
    exact grow (fun i m => (u i).mpr (.inl m)) (l.2 _ (in_side Z r' ht wt)
      (drop_one Z d (side_sub side₀) stem.1 st (no_stem Z f side₀) c))
  obtain ⟨w'',_,y',r'⟩ := id side₁
  have eq := fseq_end_rebuild_l pairs Z.1 end' y'
  subst w''
  exact grow (fun i m => (u i).mpr (.inr m)) (k.2 _ (in_side Z r' ht wt)
    (drop_one Z d (side_sub side₁) stem.1 st (no_stem Z f side₁) c))

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
