import InfinitaryCombinatorics.Forcing.LaverReading
import InfinitaryCombinatorics.Forcing.BoundingValues

/-! The union of the stems strictly dominates each ground function.
Removing finitely many successors at each node preserves splitting. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Invariants Set

def digit (p : Poset) (n : ℕ) (h : n < p.stem.length) : ℕ :=
  p.stem.reverse[n]'(by simpa using h)

noncomputable def real : ℕ → ℕ → Algebra := PrefixNames.generic (D := fun _ => ℕ)
  (fun p : Poset => p.stem.length) digit

theorem stable : PrefixNames.EndExtends (D := fun _ => ℕ) (fun p : Poset => p.stem.length) digit := by
  intro p q l
  refine ⟨(longer l).length_le,fun n h _ => ?_⟩
  exact ((longer l).reverse.getElem (i := n) (by simpa using h)).symm

theorem partition : PartitionName real :=
  PrefixNames.partition _ _ stable extend

private theorem thin (p : Poset) (f : ℕ → ℕ) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ n (hn : n < r.stem.length), p.stem.length ≤ n →
      f n ≤ digit r n hn := by
  let P (s : Node) := ∀ n (hn : n < s.reverse.length), p.stem.length ≤ n →
    f n ≤ s.reverse[n]
  have start : P p.stem := by
    intro n hn l
    rw [List.length_reverse] at hn
    exact (hn.not_ge l).elim
  have many (s) (hs : s ∈ p.tree) (ok : P s) :
      {i : ℕ | i :: s ∈ p.tree ∧ P (i :: s)}.Infinite := by
    refine ((p.split s hs).sdiff (finite_Iic (f s.reverse.length))).mono ?_
    rintro i ⟨hi,gt⟩
    refine ⟨hi,fun n hn l => ?_⟩
    change ¬ i ≤ f s.reverse.length at gt
    simp only [List.reverse_cons,List.length_append,List.length_singleton] at hn
    by_cases lt : n < s.reverse.length
    · simpa only [List.reverse_cons,List.getElem_append_left lt] using ok n lt l
    have eq : n = s.reverse.length := by omega
    subst n
    simpa only [List.reverse_cons,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      using (lt_of_not_ge gt).le
  let q := prune p P start many
  refine ⟨q,show q.tree ⊆ p.tree from fun _ m => m.1,fun r l n hn e => ?_⟩
  have m : r.stem ∈ q.tree := mem l r.root
  exact m.2 _ (p.trunk m.1) (List.suffix_refl _) n (by simpa using hn) e

theorem dominates (f : ℕ → ℕ) : leStar (checkName _ f) real = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  obtain ⟨q,l,high⟩ := thin r f
  refine ⟨q,l,r.stem.length,le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_⟩
  by_cases e : f n = a
  · subst a
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra nz
    have pos : cone q ⊓ real n b ≠ ⊥ := fun h => nz (bot_unique
      ((inf_le_inf_left _ inf_le_right).trans_eq h))
    obtain ⟨u,l',h,d⟩ := PrefixNames.read _ _ stable pos
    exact bad ((high u l' n h hn).trans_eq d)
  simp [checkName,e]

theorem unbounded (f : ℕ → ℕ) : leStar real (checkName _ f) = ⊥ := by
  by_contra nz
  have h : EventuallyLE (fun n => f n + 1) f := ground_sandwich partition (by
    rw [dominates,top_inf_eq]; exact nz)
  obtain ⟨k,hk⟩ := h
  exact Nat.not_succ_le_self _ (hk k le_rfl)

theorem not_bounding : ¬ OmegaBounding Algebra := by
  intro bound
  obtain ⟨q,_,nz,f,h⟩ := bound real partition ⊤ top_ne_bot
  have l : q ≤ leStar real (checkName _ f) := by
    rw [leStar_ground_right partition]
    exact le_iSup_of_le 0 (le_iInf fun n => le_iInf fun _ => h n)
  exact nz (bot_unique (l.trans_eq (unbounded f)))

theorem not_sacks : ¬ SacksProperty Algebra := fun h => not_bounding (sacks_iff.mp h).1

end InfinitaryCombinatorics.Forcing.Laver
