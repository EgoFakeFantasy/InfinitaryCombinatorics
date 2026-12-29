import InfinitaryCombinatorics.MAD.SimultaneousFSigmaExtension
import InfinitaryCombinatorics.MAD.SimultaneousExtension

/-!
# Fσ refinements together with strong tightness and Shelah–Steprāns

Use the two successor steps of MAD.SimultaneousExtension alongside
the Fσ requests. Every requirement refers to the same final family.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

theorem simultaneous_fsigma_strong {B : Set (Set ℕ)} (pc : pseudoIntersectionNumber = 𝔠)
    (hb : R0.AlmostDisjoint B) (size : #B < 𝔠) :
    ∃ A, B ⊆ A ∧ SimultaneousFSigma A ∧ MAD A ∧ #A = 𝔠 ∧ CompletelySeparable A ∧
      Laflamme A ∧ StronglyTight (generatedIdeal A) ∧ SS A ∧ StrongMembers A ∧ SSMembers A := by
  have low := tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding)
  have bc := le_antisymm (bounding_le_dominating.trans dominating_le_continuum) (pc.ge.trans low)
  let T := ℕ → Set ℕ
  have card : #T ≤ 𝔠 := by
    simp only [T,mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  have bound : #(T ⊕ T) ≤ 𝔠 := by
    simp only [mk_sum,lift_id]
    exact (add_le_add card card).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)
  let Q : T ⊕ T → Set (Set ℕ) → Prop := Sum.elim
    (fun X A => StrongTest (generatedIdeal A) X →
      ∃ a ∈ A, a ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ a).Nonempty)
    (fun X A => FinPositive (generatedIdeal A) (range X) →
      ∃ a ∈ A, a ⊆ ⋃₀ range X ∧ {s ∈ range X | s ⊆ a}.Infinite)
  obtain ⟨A,sub,h,hit⟩ := simultaneous_fsigma_with pc hb size bound Q (by
    rintro (X | X)
    · exact strong_step bc X
    · exact ss_step pc X)
  have st : StrongMembers A := fun X => hit (.inl X)
  have ss : SSMembers A := by
    intro F hf
    obtain ⟨e,_,rfl⟩ := finPositive_enum hf
    exact hit (.inr e) hf
  have cs := h.ordinary
  exact ⟨A,sub,h,cs.mad,cs.card,cs,h.laflamme,st.strong,ss.ss,st,ss⟩

end InfinitaryCombinatorics.MADTheory
