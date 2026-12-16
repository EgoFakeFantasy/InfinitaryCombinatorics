import InfinitaryCombinatorics.Forcing.Boolean.Mixing
import Mathlib.Order.Ideal

/-! A point is a prime Boolean evaluation, implemented as the complement
of a maximal ideal. Preservation of *arbitrary* joins would be false.
The maximum principle handles precisely the joins needed for semantics. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open Order
universe u

structure Point (B : Type u) [CompleteBooleanAlgebra B] where
  ideal : Order.Ideal B
  maximal : ideal.IsMaximal

namespace Point
variable {B : Type u} [CompleteBooleanAlgebra B] (U : Point B) {a b : B}

def holds (a : B) : Prop := a ∉ U.ideal

theorem mono (h : U.holds a) (le : a ≤ b) : U.holds b :=
  fun hb => h (U.ideal.lower le hb)

@[simp] theorem top : U.holds ⊤ := U.maximal.toIsProper.top_notMem
@[simp] theorem bot : ¬ U.holds ⊥ := fun h => h (Order.Ideal.bot_mem _)

theorem exists_point (h : b ≠ ⊥) : ∃ V : Point B, V.holds b := by
  have hp := Order.Ideal.isProper_principal_iff.mpr (show bᶜ ≠ ⊤ by simpa using h)
  obtain ⟨I, le, hi⟩ := hp.exists_le_maximal
  exact ⟨⟨I, hi⟩, hi.toIsProper.notMem_of_compl_mem (Order.Ideal.principal_le_iff.mp le)⟩

@[simp] theorem compl (a : B) : U.holds aᶜ ↔ ¬ U.holds a := by
  have decide (b : B) (hb : b ∉ U.ideal) : bᶜ ∈ U.ideal := by
    have univ := U.maximal.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem hb)
    have ht : (⊤ : B) ∈ U.ideal ⊔ Order.Ideal.principal b := by
      change ⊤ ∈ (_ : Set B)
      rw [univ]
      exact Set.mem_univ _
    obtain ⟨i, hi, j, hj, le⟩ := Order.Ideal.mem_sup.mp ht
    have htop : i ⊔ b = ⊤ := top_unique (le.trans
      (sup_le_sup_left (Order.Ideal.mem_principal.mp hj) _))
    apply U.ideal.lower _ hi
    calc
      bᶜ = (i ⊔ b) ⊓ bᶜ := by rw [htop, top_inf_eq]
      _ ≤ i := by rw [inf_sup_right, inf_compl_eq_bot, sup_bot_eq]; exact inf_le_left
  exact ⟨fun hn h => hn (decide a h), fun h ha => h (U.maximal.toIsProper.notMem_of_compl_mem ha)⟩

@[simp] theorem sup (a b : B) : U.holds (a ⊔ b) ↔ U.holds a ∨ U.holds b := by
  unfold holds
  rw [Order.Ideal.sup_mem_iff, not_and_or]

@[simp] theorem inf (a b : B) : U.holds (a ⊓ b) ↔ U.holds a ∧ U.holds b := by
  apply not_iff_not.mp
  rw [← compl, compl_inf, sup, compl, compl, not_and_or]

@[simp] theorem imp (a b : B) : U.holds (a ⇨ b) ↔ (U.holds a → U.holds b) := by
  rw [himp_eq, sup, compl, or_comm, imp_iff_not_or]

theorem join (P : Name B → B) (c : ∀ x y, Name.eqv x y ⊓ P x ≤ P y) :
    U.holds (⨆ x, P x) ↔ ∃ x, U.holds (P x) := by
  obtain ⟨x, hx⟩ := maximum P c
  exact ⟨fun h => ⟨x, hx.symm ▸ h⟩, fun ⟨y, h⟩ => U.mono h (le_iSup P y)⟩

theorem meet (P : Name B → B) (c : ∀ x y, Name.eqv x y ⊓ P x ≤ P y) :
    U.holds (⨅ x, P x) ↔ ∀ x, U.holds (P x) := by
  have k (x y : Name B) : Name.eqv x y ⊓ (P x)ᶜ ≤ (P y)ᶜ := by
    rw [le_compl_iff_disjoint_right, disjoint_iff, inf_right_comm, Name.symm x y]
    exact bot_unique ((inf_le_inf_right _ (c y x)).trans_eq inf_compl_eq_bot)
  apply not_iff_not.mp
  rw [← compl, compl_iInf, join U _ k]
  simp only [compl, not_forall]

end Point
end InfinitaryCombinatorics.Forcing.Boolean
