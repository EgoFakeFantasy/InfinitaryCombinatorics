import InfinitaryCombinatorics.Forcing.ChainCondition
import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-! A chain condition bounds all possible outputs at each coordinate.
Two union bounds are needed: regularity at the threshold itself and a
uniform bound above it, including singular targets. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B I X : Type u} [CompleteBooleanAlgebra B] {κ μ : Cardinal.{u}}
  {v : I → X → B}

def possibleRange (v : I → X → B) := ⋃ i, {x | v i x ≠ ⊥}

theorem ChainCondition.possible (cc : ChainCondition κ B)
    (h : PartitionName v) (i : I) : #{x | v i x ≠ ⊥} < κ := by
  refine cc.indexed (v := fun x : {x | v i x ≠ ⊥} => v i x.val) (fun x => x.property) ?_
  exact fun x y ne => h.2 i x.val y.val (fun e => ne (Subtype.ext e))

theorem ChainCondition.cover (cc : ChainCondition κ B) (reg : κ.IsRegular)
    (le : κ ≤ μ) (hi : #I < μ) (h : PartitionName v) : #(possibleRange v) < μ := by
  rcases le.eq_or_lt with e | lt
  · subst μ
    exact (card_iUnion_lt_iff_forall_of_isRegular reg hi).mpr (cc.possible h)
  · exact SmallUnions.uniform hi (reg.aleph0_le.trans lt.le) _ lt (fun i => (cc.possible h i).le)

/-- No positive condition forces a surjection onto X from a smaller ground index. -/
theorem ChainCondition.noCollapse (cc : ChainCondition κ B) (reg : κ.IsRegular)
    (le : κ ≤ #X) (hi : #I < #X) (h : PartitionName v) : (⨅ x, ⨆ i, v i x) = ⊥ := by
  have b := cc.cover reg le hi h
  by_contra n
  have sub : (univ : Set X) ⊆ possibleRange v := by
    intro x _
    obtain ⟨i,p⟩ := positive_join (v := fun i => v i x)
      (fun eq => n (bot_unique ((iInf_le _ x).trans_eq eq)))
    exact mem_iUnion.mpr ⟨i,p⟩
  exact ((mk_univ (α := X)).symm.trans_lt ((mk_le_mk_of_subset sub).trans_lt b)).false

/-- Every new sequence shorter than the old cofinality misses an old
upper cone. This works also for preorders. -/
theorem ChainCondition.notCofinal [Preorder X] (cc : ChainCondition κ B) (reg : κ.IsRegular)
    (le : κ ≤ Order.cof X) (hi : #I < Order.cof X) (h : PartitionName v) :
    ∃ x, (⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ := by
  have n : ¬ IsCofinal (possibleRange v) := fun co => (cc.cover reg le hi h).not_ge (Order.cof_le co)
  unfold IsCofinal at n
  push Not at n
  obtain ⟨x,hx⟩ := n
  refine ⟨x,iSup_eq_bot.mpr fun i => iSup_eq_bot.mpr fun y => iSup_eq_bot.mpr fun xy => ?_⟩
  exact Classical.byContradiction fun p => hx y (mem_iUnion.mpr ⟨i,p⟩) xy

/-- A ground response selected by a name has fewer than κ possible
values. The response space need not itself be small. -/
theorem ChainCondition.good_ground [Nontrivial B] {Y : Type u} (cc : ChainCondition κ B)
    (R : X → Y → Prop) {w : Y → B} (total : (⨆ y, w y) = ⊤)
    (anti : ∀ y z, y ≠ z → w y ⊓ w z = ⊥) :
    GoodAt R κ (fun x => event w (R x)) := by
  obtain ⟨y,hy⟩ := positive_join (v := w) (fun e => top_ne_bot (total.symm.trans e))
  refine ⟨{y | w y ≠ ⊥},⟨y,hy⟩,?_,fun x hx => ?_⟩
  · exact cc.indexed (v := fun t : {y | w y ≠ ⊥} => w t.val)
      (fun t => t.property) (fun a b ne => anti _ _ fun e => ne (Subtype.ext e))
  exact iSup_eq_bot.mpr fun a => iSup_eq_bot.mpr fun h =>
    Classical.byContradiction fun pos => hx a pos h

/-- For fixed κ the chain condition is equivalent to a uniform bound
on the possible coordinates of every partition name. -/
theorem chainCondition_iff_possible [Nontrivial B] :
    ChainCondition κ B ↔ ∀ w : B → B, (⨆ b, w b) = ⊤ →
      (∀ a b, a ≠ b → w a ⊓ w b = ⊥) → #{a | w a ≠ ⊥} < κ := by
  classical
  constructor
  · exact fun cc w _ anti => cc.indexed (v := fun t : {y | w y ≠ ⊥} => w t.val)
      (fun t => t.property) (fun a b ne => anti _ _ fun e => ne (Subtype.ext e))
  intro h A nz anti
  let u := sSup A
  let w (a : B) := if a = ⊥ then uᶜ else if a ∈ A then a else ⊥
  have valA (a) (ha : a ∈ A) : w a = a := by simp [w,nz a ha,ha]
  have top : (⨆ a, w a) = ⊤ := by
    have left : u ≤ ⨆ a, w a := sSup_le fun a ha => le_iSup_of_le a (valA a ha).symm.le
    have right : uᶜ ≤ ⨆ a, w a := le_iSup_of_le ⊥ (by simp [w])
    exact top_unique ((sup_compl_eq_top (x := u)).symm.le.trans (sup_le left right))
  have dis : ∀ a b, a ≠ b → w a ⊓ w b = ⊥ := by
    intro a b ne
    have miss (t) (ht : t ∈ A) : uᶜ ⊓ t = ⊥ :=
      bot_unique ((inf_le_inf_left _ (show t ≤ u from le_sSup ht)).trans (by simp))
    by_cases ha : a = ⊥
    · subst a
      by_cases hb : b ∈ A
      · simpa only [valA b hb,show w ⊥ = uᶜ by simp [w]] using miss b hb
      · simp [w,Ne.symm ne,hb]
    by_cases hb : b = ⊥
    · subst b
      by_cases hm : a ∈ A
      · rw [inf_comm,valA a hm,show w ⊥ = uᶜ by simp [w]]
        exact miss a hm
      · simp [w,ha,hm]
    by_cases ma : a ∈ A
    · by_cases mb : b ∈ A
      · rw [valA a ma,valA b mb]
        exact anti ma mb ne
      · simp [w,hb,mb]
    · simp [w,ha,ma]
  exact (mk_le_mk_of_subset (show A ⊆ {a | w a ≠ ⊥} from fun a ha =>
    fun e => nz a ha ((valA a ha).symm.trans e))).trans_lt (h w top dis)

end InfinitaryCombinatorics.Forcing
