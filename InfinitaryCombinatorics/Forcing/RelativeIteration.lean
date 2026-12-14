import InfinitaryCombinatorics.Forcing.RelativeLimit

/-! Goodness relative to a fixed intermediate stage along a coherent
well-ordered system of complete embeddings. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A : Type} [CompleteBooleanAlgebra A] {D E : ℕ → Type}
  {R : ∀ n, D n → E n → Prop} {θ : Cardinal}
  {J : Type} [LinearOrder J] {S : J → Type} [∀ j, CompleteBooleanAlgebra (S j)]

theorem RelativeGood.limit [Nonempty J] {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B]
    {inc : ∀ j, CompleteLatticeHom (S j) B} {base : ∀ j, CompleteLatticeHom A (S j)}
    {e : CompleteLatticeHom A B} (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (inj : ∀ j, Function.Injective (inc j)) (dense : DenseStages inc)
    (mono : Monotone (fun j => range (inc j))) (cc : ChainCondition ℵ₁ B)
    (comm : ∀ j, (inc j).comp (base j) = e)
    (h : ∀ j, RelativeGood R θ (base j)) : RelativeGood R θ e := by
  rcases dense.dichotomy mono with dir | ⟨U,c,ne,d⟩
  · exact directed_limit inj dense dir cc comm h
  exact short_limit (S := fun i : U => S i.val) (inc := fun i => inc i.val)
    (base := fun i => base i.val) reg ((le_aleph0_iff_set_countable.mpr c).trans_lt unc)
    d (fun i => comm i.val) (fun i => h i.val)

theorem RelativeGood.iteration [WellFoundedLT J] [∀ j, Nontrivial (S j)]
    (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (base : ∀ j, CompleteLatticeHom A (S j))
    (inc : ∀ j, ∀ i : Iio j, CompleteLatticeHom (S i.val) (S j))
    (inj : ∀ j i, Function.Injective (inc j i))
    (nested : ∀ j, Monotone (fun i => range (inc j i)))
    (comm : ∀ j i, (inc j i).comp (base i.val) = base j)
    (ccc : ∀ j, ChainCondition ℵ₁ (S j))
    (initial : ∀ j, IsEmpty (Iio j) → RelativeGood R θ (base j))
    (step : ∀ j (i : Iio j), IsGreatest (Iio j) i.val → RelativeGood R θ (inc j i))
    (dense : ∀ j, Nonempty (Iio j) → (¬ ∃ i, IsGreatest (Iio j) i) →
      DenseStages (S := fun i : Iio j => S i.val) (inc j)) :
    ∀ j, RelativeGood R θ (base j) := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases isEmpty_or_nonempty (Iio j) with empty | ne
    · exact initial j empty
    by_cases ex : ∃ i, IsGreatest (Iio j) i
    · obtain ⟨i,hi⟩ := ex
      rw [← comm j ⟨i,hi.1⟩]
      exact RelativeGood.trans reg (ih i hi.1) (step j ⟨i,hi.1⟩ hi)
    exact RelativeGood.limit (S := fun i : Iio j => S i.val) (inc := inc j)
      (base := fun i => base i.val) reg unc (inj j) (dense j ne ex)
      (nested j) (ccc j) (comm j) (fun i => ih i.val i.property)


end InfinitaryCombinatorics.Forcing
