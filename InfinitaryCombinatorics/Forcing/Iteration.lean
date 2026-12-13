import InfinitaryCombinatorics.Forcing.StageReading
import InfinitaryCombinatorics.Forcing.Successor

/-! Goodness along a well-ordered system of ccc complete Boolean algebras.
The finite-support input at a limit is density of the union of the earlier
algebras. No density assumption of this kind is made for countable support. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {X J : Type u} [LinearOrder J] [WellFoundedLT J] {D : ℕ → Type u}
  {S : J → Type u} [∀ j, CompleteBooleanAlgebra (S j)] [∀ j, Nontrivial (S j)]
  {T : ℕ → X → ∀ n, D n → Prop} {θ : Cardinal.{u}}

/-- At the first stage and in the relative successor bases, small means
strictly less than θ. No restriction on the order type of the iteration. -/
theorem RowsGood.iteration (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (inc : ∀ j, ∀ i : Iio j, CompleteLatticeHom (S i.val) (S j))
    (inj : ∀ j i, Function.Injective (inc j i))
    (nested : ∀ j, Monotone (fun i => range (inc j i)))
    (ccc : ∀ j, ChainCondition ℵ₁ (S j))
    (base : ∀ j, IsEmpty (Iio j) → ∃ P : Set (S j), DenseBasis P ∧ #P < θ)
    (step : ∀ j (i : Iio j), IsGreatest (Iio j) i.val →
      ∃ P : Set (S j), DenseOver (inc j i) P ∧ #P < θ)
    (limit : ∀ j, Nonempty (Iio j) → (¬ ∃ i, IsGreatest (Iio j) i) →
      DenseStages (S := fun i : Iio j => S i.val) (inc j)) :
    ∀ j, RowsGood T θ (S j) := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases isEmpty_or_nonempty (Iio j) with empty | ne
    · obtain ⟨_,d,h⟩ := base j empty
      exact RowsGood.of_dense d h
    by_cases ex : ∃ i, IsGreatest (Iio j) i
    · obtain ⟨i,hi⟩ := ex
      obtain ⟨_,d,h⟩ := step j ⟨i,hi.1⟩ hi
      exact RowsGood.successor reg (ih i hi.1) d h
    exact RowsGood.limit (S := fun i : Iio j => S i.val) (inc := inc j)
      reg unc (inj j) (limit j ne ex) (nested j) (ccc j) (fun i => ih i.val i.property)


end InfinitaryCombinatorics.Forcing
