import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Finite packet menu anchors

The local combinatorial step of the rich-packet poison. Distinct anchor
positions can be chosen simultaneously from a finite menu whenever each
eligible menu member has sufficiently many free positions. No forcing or
preservation claim is made in this file.
-/
namespace Formalizations.MeetingMADNegative

open Finset

/-- Greedy distinct representatives, expressed on the actual finite menu. -/
theorem finite_menu_representatives {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (C : ι → Finset α)
    (h : ∀ i ∈ I, I.card ≤ (C i).card) :
    ∃ f : I → α, Function.Injective f ∧ ∀ i : I, f i ∈ C i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨fun i => False.elim (notMem_empty _ i.property), ?_, ?_⟩
      · intro a _ _
        exact False.elim (notMem_empty _ a.property)
      · intro i
        exact False.elim (notMem_empty _ i.property)
  | @insert a I ha ih =>
      have hc : ∀ i ∈ I, I.card ≤ (C i).card := by
        intro i hi
        exact (card_le_card (subset_insert a I)).trans (h i (mem_insert_of_mem hi))
      obtain ⟨f, hfi, hfC⟩ := ih hc
      let R : Finset α := Finset.univ.image f
      have hR : R.card = I.card := by
        simp [R, Finset.card_image_of_injective _ hfi]
      have hCa : I.card + 1 ≤ (C a).card := by
        simpa [card_insert_of_notMem ha] using h a (mem_insert_self a I)
      have hn : ¬ C a ⊆ R := by
        intro hs
        have := card_le_card hs
        omega
      obtain ⟨x, hxC, hxR⟩ := Finset.not_subset.mp hn
      let g : ↥(insert a I) → α := fun i =>
        if hi : (i : ι) = a then x else f ⟨i, mem_of_mem_insert_of_ne i.property hi⟩
      have hg_old (i : (insert a I : Finset ι)) (hi : (i : ι) ≠ a) :
          g i = f ⟨i, mem_of_mem_insert_of_ne i.property hi⟩ := dite_eq_right hi
      refine ⟨g, ?_, ?_⟩
      · intro i j hij
        by_cases hi : (i : ι) = a <;> by_cases hj : (j : ι) = a
        · exact Subtype.ext (hi.trans hj.symm)
        · exfalso
          have hx : x = f ⟨j, mem_of_mem_insert_of_ne j.property hj⟩ := by
            simpa [g, hi, hj] using hij
          exact hxR (mem_image.mpr ⟨_, mem_univ _, hx.symm⟩)
        · exfalso
          have hx : f ⟨i, mem_of_mem_insert_of_ne i.property hi⟩ = x := by
            simpa [g, hi, hj] using hij
          exact hxR (mem_image.mpr ⟨_, mem_univ _, hx⟩)
        · rw [hg_old i hi, hg_old j hj] at hij
          exact Subtype.ext (congrArg (fun u : I => u.val) (hfi hij))
      · intro i
        by_cases hi : (i : ι) = a
        · simpa [g, hi] using hxC
        · rw [hg_old i hi]
          exact hfC ⟨i, mem_of_mem_insert_of_ne i.property hi⟩

/-- The finite menu poison after discarding old positions: at most `r` points
of the packet lie outside the free positions, each high subset loses at most
that many points, and hence there are distinct free representatives. -/
theorem anchor_high_menu {α : Type*} [DecidableEq α]
    (Q P : Finset α) (M : Finset (Finset α)) (r : ℕ)
    (_hPQ : P ⊆ Q) (hr : (Q \ P).card ≤ r)
    (hM : ∀ B ∈ M, B ⊆ Q ∧ M.card + r ≤ B.card) :
    ∃ f : M → α, Function.Injective f ∧ ∀ B : M, f B ∈ (B : Finset α) ∩ P := by
  apply finite_menu_representatives M (fun B => B ∩ P)
  intro B hB
  have hdsub : B \ P ⊆ Q \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨(hM B hB).1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hd : (B \ P).card ≤ r := (card_le_card hdsub).trans hr
  have hc : (B ∩ P).card + (B \ P).card = B.card := by
    rw [← card_union_of_disjoint (disjoint_inf_sdiff : Disjoint (B ∩ P) (B \ P))]
    have hu : (B ∩ P) ∪ (B \ P) = B := by
      ext x
      simp
    rw [hu]
  have hm := (hM B hB).2
  omega

/-- Reified anchor set has exactly the number of high menu members. -/
theorem anchor_high_menu_set {α : Type*} [DecidableEq α]
    (Q P : Finset α) (M : Finset (Finset α)) (r : ℕ)
    (hPQ : P ⊆ Q) (hr : (Q \ P).card ≤ r)
    (hM : ∀ B ∈ M, B ⊆ Q ∧ M.card + r ≤ B.card) :
    ∃ A : Finset α, A ⊆ P ∧ A.card = M.card ∧
      (∀ B ∈ M, (A ∩ B).Nonempty) := by
  obtain ⟨f, hf, hmem⟩ := anchor_high_menu Q P M r hPQ hr hM
  let A : Finset α := Finset.univ.image f
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact (mem_inter.mp (hmem i)).2
  · simp [A, Finset.card_image_of_injective _ hf]
  · intro B hB
    exact ⟨f ⟨B,hB⟩, mem_inter.mpr ⟨mem_image.mpr ⟨⟨B,hB⟩,mem_univ _,rfl⟩,
      (mem_inter.mp (hmem ⟨B,hB⟩)).1⟩⟩

/-- Fixed-arity unit weights: quantitative high-mass condition supplies the
cardinality hypothesis needed for the local menu selection. -/
theorem anchor_uniform_mass_menu {α : Type*} [DecidableEq α]
    (Q P : Finset α) (M : Finset (Finset α)) (r k : ℕ) (ε : ℝ)
    (hPQ : P ⊆ Q) (hPk : k ≤ P.card)
    (hr : (Q \ P).card ≤ r)
    (hε : 0 ≤ ε) (hlarge : (M.card + r : ℝ) ≤ ε * (k : ℝ))
    (hM : ∀ B ∈ M, B ⊆ Q ∧ ε * (Q.card : ℝ) ≤ (B.card : ℝ)) :
    ∃ A : Finset α, A ⊆ P ∧ A.card = M.card ∧ ∀ B ∈ M, (A ∩ B).Nonempty := by
  apply anchor_high_menu_set Q P M r hPQ hr
  intro B hB
  refine ⟨(hM B hB).1, ?_⟩
  have hkQ : (k : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hPk.trans (card_le_card hPQ)
  have hm : (M.card + r : ℝ) ≤ (B.card : ℝ) :=
    hlarge.trans ((mul_le_mul_of_nonneg_left hkQ hε).trans (hM B hB).2)
  exact_mod_cast hm

#print axioms finite_menu_representatives
#print axioms anchor_high_menu
#print axioms anchor_high_menu_set
#print axioms anchor_uniform_mass_menu

end Formalizations.MeetingMADNegative
