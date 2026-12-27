import Formalizations.MeetingMADNegative.BudgetCondition
import Mathlib.SetTheory.Cardinal.Continuum

/-! Every actual weighted rich packet condition has a real code. -/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal
open Cardinal

abbrev TreeCode := Node ⊕ ((Node × Packet) ⊕ (Node × ℕ))

def BudgetTree.code {U E k w} (T : BudgetTree U E k w) : Set TreeCode :=
  {x | match x with
    | Sum.inl t => t=T.stem
    | Sum.inr (Sum.inl (t,Q)) => Q ∈ T.succ t
    | Sum.inr (Sum.inr (t,n)) => n=T.minBudget t }

theorem BudgetTree.code_injective {U E k w} :
    Function.Injective (BudgetTree.code (U := U) (E := E) (k := k) (w := w)) := by
  intro P Q h
  have hstem : P.stem=Q.stem := by
    have hp : Sum.inl P.stem ∈ P.code := rfl
    rw [h] at hp
    exact hp
  have hsucc : P.succ=Q.succ := by
    funext t
    ext x
    change Sum.inr (Sum.inl (t,x)) ∈ P.code ↔ Sum.inr (Sum.inl (t,x)) ∈ Q.code
    rw [h]
  have hmin : P.minBudget=Q.minBudget := by
    funext t
    have hp : Sum.inr (Sum.inr (t,P.minBudget t)) ∈ P.code := rfl
    rw [h] at hp
    exact hp
  cases P
  cases Q
  simp_all

/-- Size of the actual forcing is at most continuum, so CH gives the
small iterand hypothesis without counting a weaker abstract code. -/
theorem BudgetTree.card_le_continuum {U E k w} :
    #(BudgetTree U E k w) ≤ 𝔠 := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat TreeCode
  let g (T : BudgetTree U E k w) : Set ℕ := f '' T.code
  have hg : Function.Injective g := by
    intro P Q h
    apply BudgetTree.code_injective
    ext x
    constructor
    · intro hx
      have hm : f x ∈ g Q := h ▸ Set.mem_image_of_mem f hx
      obtain ⟨y,hy,he⟩ := hm
      exact (hf he) ▸ hy
    · intro hx
      have hm : f x ∈ g P := h.symm ▸ Set.mem_image_of_mem f hx
      obtain ⟨y,hy,he⟩ := hm
      exact (hf he) ▸ hy
  exact (mk_le_of_injective hg).trans_eq mk_set_nat

#print axioms BudgetTree.card_le_continuum
end Formalizations.MeetingMADNegative
