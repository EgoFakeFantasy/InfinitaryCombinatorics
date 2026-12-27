import Formalizations.CHBracket.TreeLabels

/-!
# Fusion of perfect trees at all internal grades

For each grade one member of the family serves as a reference tree.
Every other tree contains a subtree preserving that grade of the
reference tree. The subtrees need not be chosen simultaneously.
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

set_predicate Stable_d / treeStable_m (w B E) in S using I :=
  ⟪∀ m ∈ w, ∃ p ∈ E, ∀ q ∈ E, ∃ r, r ⊆ q ∧ protectedKeeps_sat_l(w,B,m,p,r)⟫

set_predicate Limit_d / treeLimit_m (w B E x) in S using I :=
  ⟪(∀ q ∈ E, x ⊆ q) ∧
    (∀ p m, (∀ q ∈ E, ∃ r, r ⊆ q ∧ protectedKeeps_sat_l(w,B,m,p,r)) →
      (∃ q ∈ E, q ⊆ p) → protectedKeeps_sat_l(w,B,m,p,x))⟫

end

include Z

theoremₛ split_inter (d : ∀ y, S.mem y x ↔ ∀ q, S.mem q E → S.mem y q)
    (sp : Split_d pairs w B p s) (all : ∀ q, S.mem q E → Split_d pairs w B q s) :
    Split_d pairs w B x s := by
  refine ⟨(d _).mpr (fun q h => (all _ h).1),?_⟩
  intro a ha
  obtain ⟨v,_,e⟩ := sp.2 _ ha
  refine ⟨v,(d _).mpr ?_,e⟩
  intro q hq
  obtain ⟨u,hu,g⟩ := (all _ hq).2 _ ha
  exact fseq_end_rebuild_l pairs Z.1 g e ▸ hu

theoremₛ fusion (hw : S.IsOmega w) (ord : treeOrder) (sub : S.MemberSubset E A)
    (stable : Stable_d pairs w B E) :
    ∃ x, S.mem x A ∧ (∀ y, S.mem y x ↔ ∀ q, S.mem q E → S.mem y q) ∧
      Limit_d pairs w B E x := by
  obtain ⟨o,emp,ow⟩ := hw.1.1
  obtain ⟨p,hp,_⟩ := stable _ ow
  have f := ((ord.cond _).mp (sub _ hp)).1
  obtainₛ x,k := ⟪y ∈ p | ∀ q ∈ E, y ∈ q⟫
  have d y : S.mem y x ↔ ∀ q, S.mem q E → S.mem y q :=
    (k _).trans ⟨And.right,fun h => ⟨h _ hp,h⟩⟩
  have limit : Limit_d pairs w B E x := by
    refine ⟨fun q h y m => (d y).mp m q h,?_⟩
    rintro v m a ⟨q,hq,qv⟩
    refine ⟨fun _ h => qv _ ((d _).mp h _ hq),?_⟩
    intro s hs c
    apply split_inter Z d hs
    intro r hr
    obtain ⟨r',l,t⟩ := a _ hr
    exact grow l (t.2 _ hs c)
  have tree : perfect x := by
    have down : S.MemberSubset x X := fun _ t => f.2.2.1.1 _ (limit.1 _ hp _ t)
    refine ⟨f.1,f.2.1,⟨down,?_⟩,⟨o,(d _).mpr ?_,emp⟩,?_⟩
    · intro y hy v hv vy
      exact (d _).mpr (fun _ e => ((ord.cond _).mp (sub _ e)).1.2.2.1.2 _ ((d _).mp hy _ e) _ hv vy)
    · intro q hq
      obtain ⟨v,hv,e⟩ := ((ord.cond _).mp (sub _ hq)).1.2.2.2.1
      exact Z.1.eq_of_same_members _ _ (fun t => ⟨fun j => (e t j).elim,fun j => (emp t j).elim⟩) ▸ hv
    intro t ht
    obtain ⟨n,hn,l⟩ := (f.2.1 _).mp (down _ ht)
    obtain ⟨m,a,b⟩ := hw.1.2 _ hn
    obtain ⟨q,hq,u⟩ := stable m b
    have g := ((ord.cond _).mp (sub _ hq)).1
    obtain ⟨s,ts,j⟩ := nearest Z hw g ((d _).mp ht _ hq)
    have c := labelled Z hw g ((d _).mp ht _ hq) (s := s) ⟨ts,j⟩ (BinaryTree.length Z hw hn l) a
    have split := (limit.2 q m u ⟨q,hq,fun _ e => e⟩).2 _ j.1 c
    exact ⟨s,split.1,ts,split.2⟩
  exact ⟨x,(ord.cond _).mpr ⟨tree,fun e => Bool.noConfusion e⟩,d,limit⟩


theoremₛ sequence (hw : S.IsOmega w) (ord : treeOrder)
    (f : S.IsSetFunctionFromTo pairs F w A)
    (d : ∀ i j p q, S.mem i j → Entry_d S i p F → Entry_d S j q F → S.MemberSubset q p)
    (eventually : ∀ m, S.mem m w → ∃ i p, Entry_d S i p F ∧
      ∀ j q, S.mem i j → Entry_d S j q F → Keeps_d pairs w B m p q) :
    ∃ x, S.mem x A ∧ (∀ y, S.mem y x ↔ ∀ i q, Entry_d S i q F → S.mem y q) ∧
      ∀ i p m, Entry_d S i p F → (∀ j q, S.mem i j → Entry_d S j q F → Keeps_d pairs w B m p q) →
        Keeps_d pairs w B m p x := by
  obtain ⟨E,e⟩ := ZF.exists_range_of_setFunction zf pairs f.1 f.2.1
  have sub : S.MemberSubset E A := by
    intro p hp
    obtain ⟨i,h⟩ := (e _).mp hp
    exact f.output_mem_of_pairMember h
  have useLater i p m (a : Entry_d S i p F)
      (h : ∀ j q, S.mem i j → Entry_d S j q F → Keeps_d pairs w B m p q) :
      ∀ q, S.mem q E → ∃ r, S.MemberSubset r q ∧ Keeps_d pairs w B m p r := by
    intro q hq
    obtain ⟨j,l⟩ := (e _).mp hq
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 (f.input_mem_of_pairMember a)
        (f.input_mem_of_pairMember l) with eq|lt|lt
    · subst j
      have pq := f.1.2 _ _ _ a l
      subst q
      exact ⟨p,fun _ e => e,refl _ _ _ _ _⟩
    · exact ⟨q,fun _ e => e,h _ _ lt l⟩
    exact ⟨p,d _ _ _ _ lt l a,refl _ _ _ _ _⟩
  have stable : Stable_d pairs w B E := by
    intro m hm
    obtain ⟨i,p,a,g⟩ := eventually _ hm
    exact ⟨p,(e _).mpr ⟨i,a⟩,useLater _ _ _ a g⟩
  obtain ⟨x,hx,k,h⟩ := fusion Z hw ord sub stable
  refine ⟨x,hx,fun y => (k _).trans ⟨fun t i q u => t _ ((e _).mpr ⟨i,u⟩),?_⟩,
    fun i p m a g => h.2 _ _ (useLater _ _ _ a g) ⟨p,(e _).mpr ⟨i,a⟩,fun _ t => t⟩⟩
  intro t q hq
  obtain ⟨i,u⟩ := (e _).mp hq
  exact t i q u

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
