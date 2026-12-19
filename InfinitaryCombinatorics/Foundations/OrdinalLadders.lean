import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! Ordinal ladders, C-sequences and stationarity relative to Mathlib clubs. -/

namespace InfinitaryCombinatorics
open Set
universe u

/-- A strictly increasing omega ladder cofinal in the ordinal `α`. -/
structure Ladder (α : Ordinal.{u}) where
  seq : ℕ → Ordinal.{u}
  increasing : StrictMono seq
  below : ∀ n, seq n < α
  cofinal : ∀ β < α, ∃ n, β < seq n

namespace Ladder
variable {α : Ordinal.{u}} (C : Ladder α)

def initialSegment (n : ℕ) : Fin n → Ordinal.{u} := fun i => C.seq i.val

theorem initialSegment_strictMono (n : ℕ) : StrictMono (C.initialSegment n) :=
  fun _ _ h => C.increasing h

theorem eventually_above {β : Ordinal.{u}} (hβ : β < α) :
    ∃ N, ∀ n ≥ N, β < C.seq n := by
  obtain ⟨N, hN⟩ := C.cofinal β hβ
  exact ⟨N, fun n hn => hN.trans_le (C.increasing.monotone hn)⟩

theorem eventually_above_finite {F : Set Ordinal.{u}} (hF : F.Finite)
    (hbelow : ∀ β ∈ F, β < α) : ∃ N, ∀ n ≥ N, ∀ β ∈ F, β < C.seq n := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert β F hb hF ih =>
      obtain ⟨N, hN⟩ := ih (fun γ hγ => hbelow γ (mem_insert_of_mem _ hγ))
      obtain ⟨M, hM⟩ := C.eventually_above (hbelow β (mem_insert _ _))
      refine ⟨max N M, ?_⟩
      intro n hn γ hγ
      rcases mem_insert_iff.mp hγ with rfl | hγ
      · exact hM n ((le_max_right _ _).trans hn)
      · exact hN n ((le_max_left _ _).trans hn) γ hγ

theorem ordinal_ne_zero (C : Ladder α) : α ≠ 0 := ne_of_gt ((show (0 : Ordinal) ≤ C.seq 0 from bot_le).trans_lt (C.below 0))

theorem ordinal_ne_succ (C : Ladder α) (β : Ordinal.{u}) : α ≠ Order.succ β := by
  intro h
  obtain ⟨n, hn⟩ := C.cofinal β (h ▸ Order.lt_succ β)
  have hle : C.seq n ≤ β := Order.le_of_lt_succ (h ▸ C.below n)
  exact (not_lt_of_ge hle) hn

end Ladder

abbrev LimitBelow (κ : Ordinal.{u}) := {α : Ordinal.{u} // α < κ ∧ Order.IsSuccLimit α}
abbrev CSequence (κ : Ordinal.{u}) := (α : LimitBelow κ) → Ladder α.val

/-- Stationarity relative to the existing mathlib notion of club. -/
def Stationary {α : Type*} [LinearOrder α] (S : Set α) : Prop :=
  ∀ C : Set α, IsClub C → (S ∩ C).Nonempty

theorem Stationary.mono {α : Type*} [LinearOrder α] {S T : Set α}
    (hS : Stationary S) (hST : S ⊆ T) : Stationary T := by
  intro C hC
  obtain ⟨x, hx, hxc⟩ := hS C hC
  exact ⟨x, hST hx, hxc⟩

theorem Stationary.inter_club {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {S C : Set α} (hS : Stationary S) (hC : IsClub C) (hα : Order.cof α ≠ Cardinal.aleph0) :
    Stationary (S ∩ C) := by
  intro D hD
  obtain ⟨x, hx, hxc, hxd⟩ := hS (C ∩ D) (hC.inter hα hD)
  exact ⟨x, ⟨hx, hxc⟩, hxd⟩

end InfinitaryCombinatorics
