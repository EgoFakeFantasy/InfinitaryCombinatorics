import InfinitaryCombinatorics.MAD.StrongTightExtension
import InfinitaryCombinatorics.MAD.ShelahStepransExtension

/-!
# One extension meeting both strong-tightness and Shelah–Steprāns tests

Combine the successor steps for Propositions 45 and 47 of Brendle,
Guzmán, Hrušák and Raghavan, *Combinatorial properties of MAD families*
(arXiv:2206.14936). The joint conclusion here is an application of those
constructions, not a claim that the paper states the joint form.

All tests refer to the final generated ideal. We run one recursion, not
two separate extensions: both conclusions need the very same family.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

/-- Keep every member of the prescribed infinite AD seed. For the final
family, every strong test has an actual member inside its union meeting
every row, and every positive block family has an actual member inside
its union containing infinitely many whole blocks. -/
theorem simultaneousSSStrong {A : Set (Set ℕ)}
    (pc : pseudoIntersectionNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      StronglyTight (generatedIdeal D) ∧ SS D ∧ StrongMembers D ∧ SSMembers D := by
  have low := tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding)
  have bc := le_antisymm (bounding_le_dominating.trans dominating_le_continuum) (pc.ge.trans low)
  let T := ℕ → Set ℕ
  have ht : #T ≤ 𝔠 := by
    simp only [T,mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  have ht' : #(T ⊕ T) ≤ 𝔠 := by
    simp only [mk_sum,lift_id]
    exact (add_le_add ht ht).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)
  let P : T ⊕ T → Set (Set ℕ) → Prop := Sum.elim
    (fun X D => StrongTest (generatedIdeal D) X →
      ∃ a ∈ D, a ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ a).Nonempty)
    (fun X D => FinPositive (generatedIdeal D) (range X) →
      ∃ a ∈ D, a ⊆ ⋃₀ range X ∧ {s ∈ range X | s ⊆ a}.Infinite)
  have step : ∀ t B, R0.AlmostDisjoint B → #B < 𝔠 →
      ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D → P t D := by
    rintro (X|X)
    · exact strong_step bc X
    · exact ss_step pc X
  obtain ⟨D,sub,hd,hit⟩ := run_ad ht' P ha hc step
  have st : StrongMembers D := fun X => hit (.inl X)
  have ss : SSMembers D := by
    intro F hf
    obtain ⟨e,_,rfl⟩ := finPositive_enum hf
    exact hit (.inr e) hf
  have sep := st.separable hd
  exact ⟨D,sub,sep.mad,sep.card,sep,st.strong,ss.ss,st,ss⟩

end InfinitaryCombinatorics.MADTheory
