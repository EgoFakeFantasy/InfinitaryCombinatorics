/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified for InfinitaryCombinatorics, Lean 4.30. See docs/TopologyByExample.md.
-/
import InfinitaryCombinatorics.Principles.Martin

/-! Forget the lexicographic order on the ambient function type. The
prefix relation uses just function evaluation and the order on heights. -/
namespace InfinitaryCombinatorics.TBE
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] [SuccOrder X]

/-- Initial-segment extension of coded nodes. -/
def IsPrefix {N : Set ((X → ℤ))} (height : N → X) (s t : N) : Prop :=
  height s ≤ height t ∧ ∀ a < height s, s.val a = t.val a

/-- A normal binary Souslin tree, specified entirely in terms of sequences and order. -/
structure BinarySouslinTree (X : Type u) [LinearOrder X] [SuccOrder X] where
  /-- The family of padded binary sequences. -/
  nodes : Set ((X → ℤ))
  /-- At least one node exists. -/
  nonempty : nodes.Nonempty
  /-- The countable ordinal length of a node. -/
  height : nodes → X
  /-- Letters before the length are binary. -/
  binary : ∀ t a, a < height t → t.val a = -1 ∨ t.val a = 1
  /-- The padding after the length is zero. -/
  zero : ∀ t a, height t ≤ a → t.val a = 0
  /-- Initial segments belong to the tree. -/
  initial : ∀ t a, a ≤ height t → ∃ s, height s = a ∧ IsPrefix height s t
  /-- Every node has both binary immediate successors. -/
  split : ∀ t (e : ℤ), (e = -1 ∨ e = 1) →
    ∃ s, height s = Order.succ (height t) ∧ IsPrefix height t s ∧ s.val (height t) = e
  /-- Every node extends to every higher countable level. -/
  normal : ∀ t a, height t ≤ a → ∃ s, height s = a ∧ IsPrefix height t s
  /-- All families of pairwise incompatible nodes are countable. -/
  antichains : ∀ A : Set nodes,
    (∀ s ∈ A, ∀ t ∈ A, s ≠ t → ¬IsPrefix height s t) → A.Countable

namespace BinarySouslinTree
variable (T : BinarySouslinTree X)

omit [SuccOrder X] in
private theorem same {N : Set (X → ℤ)} (h : N → X)
    (zero : ∀ t a, h t ≤ a → t.val a = 0) {s t : N}
    (he : h s = h t) (hs : IsPrefix h s t) : s = t := by
  apply Subtype.ext
  funext a
  rcases lt_or_ge a (h s) with ha | ha
  · exact hs.2 a ha
  · exact (zero s a ha).trans (zero t a (he ▸ ha)).symm

def tree : LevelTree X T.nodes where
  level i := {t | T.height t = i}
  rel i s j t := T.height s = i ∧ T.height t = j ∧ i < j ∧ IsPrefix T.height s t
  valid := fun h => ⟨h.2.2.1,h.1,h.2.1⟩
  trans := by
    rintro i s j t k u ⟨hs,ht,hij,hst⟩ ⟨_,hu,hjk,htu⟩
    exact ⟨hs,hu,hij.trans hjk,hst.1.trans htu.1,fun a ha =>
      (hst.2 a ha).trans (htu.2 a (ha.trans_le hst.1))⟩
  pred := by
    intro i j t hij ht
    obtain ⟨s,hs,hst⟩ := T.initial t i (hij.le.trans_eq (show T.height t = j from ht).symm)
    refine ⟨s,⟨hs,ht,hij,hst⟩,?_⟩
    rintro u ⟨hu,_,_,hut⟩
    have he := hu.trans hs.symm
    exact same T.height T.zero he ⟨he.le,fun a ha =>
      (hut.2 a ha).trans (hst.2 a (he ▸ ha)).symm⟩

theorem thin (hsize : #X = ℵ₁) : T.tree.IsTree := by
  constructor
  · intro i
    obtain ⟨t,ht⟩ := T.nonempty
    rcases le_total i (T.height ⟨t,ht⟩) with h | h
    · obtain ⟨u,hu,_⟩ := T.initial _ _ h
      exact ⟨u,hu⟩
    · obtain ⟨u,hu,_⟩ := T.normal _ _ h
      exact ⟨u,hu⟩
  · intro i
    rw [hsize, lt_aleph_one_iff, le_aleph0_iff_set_countable]
    exact T.antichains _ fun s hs t ht hn h => hn
      (same T.height T.zero ((show T.height s = i from hs).trans
        (show T.height t = i from ht).symm) h)

theorem cc (hsize : #X = ℵ₁) : T.tree.ChainCondition := by
  intro A ha
  have ht (p : X × T.nodes) (hp : p ∈ A) : T.height p.2 = p.1 := ha.1 p hp
  have hct : (Prod.snd '' A).Countable := by
    apply T.antichains
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn h
    have hlt := lt_of_le_of_ne h.1 (fun he => hn (same T.height T.zero he h))
    exact ha.2 p hp q hq ⟨ht p hp,ht q hq,by rwa [← ht p hp,← ht q hq],h⟩
  rw [hsize, lt_aleph_one_iff, le_aleph0_iff_set_countable]
  apply (hct.image fun t => (T.height t,t)).mono
  exact fun p hp => ⟨p.2,mem_image_of_mem _ hp,Prod.ext (ht p hp) rfl⟩

theorem suslin [WellFoundedLT X] [NoMaxOrder X] (hsize : #X = ℵ₁) : T.tree.Suslin := by
  apply T.tree.splitting_suslin (T.thin hsize) _ (T.cc hsize)
  intro i j hij hj t ht
  have hi : T.height t = i := ht
  have he : Order.succ (T.height t) = j := by
    rw [hi]
    exact le_antisymm (Order.succ_le_of_lt hij) (hj _ (Order.lt_succ i))
  obtain ⟨l,hl,hpl,el⟩ := T.split t (-1) (Or.inl rfl)
  obtain ⟨r,hr,hpr,er⟩ := T.split t 1 (Or.inr rfl)
  refine ⟨l,r,⟨hi,hl.trans he,hij,hpl⟩,⟨hi,hr.trans he,hij,hpr⟩,?_⟩
  intro hh
  subst r
  have : (-1 : ℤ) = 1 := el.symm.trans er
  omega

theorem pruned : T.tree.Pruned := by
  intro i j hij t ht
  have hi : T.height t = i := ht
  obtain ⟨s,hs,hp⟩ := T.normal t j (hi.le.trans hij.le)
  exact ⟨s,hi,hs,hij,hp⟩

theorem not_martin [WellFoundedLT X] [NoMaxOrder X] (hsize : #X = ℵ₁) :
    ¬ MartinFor X (X × T.nodes) :=
  fun h => T.tree.not_suslin_of_martin hsize h T.pruned (T.suslin hsize)

end BinarySouslinTree
end InfinitaryCombinatorics.TBE
