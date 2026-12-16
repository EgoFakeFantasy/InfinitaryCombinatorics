import InfinitaryCombinatorics.Forcing.LongResponses
import InfinitaryCombinatorics.Forcing.LongExact
import InfinitaryCombinatorics.Forcing.LaverSuccessor
import InfinitaryCombinatorics.Forcing.RelativeLocalizer

/-! Exact Boolean values from stage maps. Each commuting triangle
exhibits a copy of the required two-step behavior at the limit.
The index need not have regular size for the cofinality calculation. -/
namespace InfinitaryCombinatorics.Forcing.LongLimit
open Set Cardinal Invariants Invariants.Relational

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}

def LaverSteps (e : ∀ i, CompleteLatticeHom (Completion (P i)) B) : Prop :=
  ∀ i, ∃ g : CompleteLatticeHom (Completion (RelativeLaver.Stage (P i))) B,
    ∀ a, g (RelativeLaver.projection.embed a) = e i a

def LocalizerSteps (e : ∀ i, CompleteLatticeHom (Completion (P i)) B) (w : ℕ → ℕ) : Prop :=
  ∀ i, ∃ g : CompleteLatticeHom (Completion (RelativeLocalizer.Stage (P i) w)) B,
    ∀ a, g ((RelativeLocalizer.projection (h := w)).embed a) = e i a

theorem laver (h : LongLimit e) (step : LaverSteps e) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) := by
  refine h.dominating_pair fun i => ?_
  exact transport (R := fun _ => (· ≤ ·)) (E := fun _ => ℕ) (h.injective i)
    RelativeLaver.projection.embed (step i) RelativeLaver.partition RelativeLaver.dominates

theorem localizer (h : LongLimit e) {w : ℕ → ℕ} (grow : Localizer.Grows w)
    (step : LocalizerSteps e w) :
    TailPair B (caught w) (Order.cof I) (Order.cof I) ∧
    BoundingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) (Order.cof I) := by
  refine h.localization w fun i => ?_
  exact transport (R := caught w) (E := NatSlot w) (h.injective i)
    (RelativeLocalizer.projection (h := w)).embed (step i)
    RelativeLocalizer.partition (RelativeLocalizer.captures grow)

variable (h : LongLimit e) (reg : Order.cof I = #I)
  (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠)
  (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (regular : (#I).IsRegular)

include h reg proper size ch regular

theorem laver_continuum (step : LaverSteps e) : LongContinuumValue B #I := by
  apply h.continuum_of_dominating reg proper size ch regular
  rw [← reg]
  exact (h.laver step).2

theorem localizer_continuum {w : ℕ → ℕ} (grow : Localizer.Grows w)
    (step : LocalizerSteps e w) : LongContinuumValue B #I := by
  apply h.continuum_of_dominating reg proper size ch regular
  rw [← reg]
  exact (h.localizer grow step).2.2

end InfinitaryCombinatorics.Forcing.LongLimit
