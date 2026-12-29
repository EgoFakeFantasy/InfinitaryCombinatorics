import InfinitaryCombinatorics.MAD.ColumnComponents

/-!
# Infinite tests inside the triangular ideal

Every column component contains its whole column. For a layer, the
graph of its bound avoids every earlier bound modulo finite sets.
These infinite witnesses survive the passage to decreasing tests,
even after restricting each test to a fixed small set of the
triangular ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter

variable {X : Type} [LinearOrder X]

theorem columnComponents_infinite (f : X → ℕ → ℕ)
    (strict : ∀ i j, i < j → ∀ᶠ n in atTop, f i n < f j n) (a : ℕ ⊕ X) :
    ∃ s : Set ℕ, s.Infinite ∧ (columnComponents f a).Small (· ∈ s) := by
  cases a with
  | inl j =>
    refine ⟨encodedColumn j,?_,(columnComponents_small f (.inl j) _).mpr (AlmostSubset.refl _)⟩
    have inj : Function.Injective (fun n => Nat.pair n j) :=
      fun _ _ h => (Nat.pair_eq_pair.mp h).1
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    simp [encodedColumn]
  | inr i =>
    let line (n : ℕ) := Nat.pair (f i n) n
    have inj : Function.Injective line := fun _ _ h => (Nat.pair_eq_pair.mp h).2
    have sub : range line ⊆ columnBound (f i) := by
      rintro _ ⟨n,rfl⟩
      simp [line,columnBound]
    refine ⟨range line,infinite_range_of_injective inj,
      (columnComponents_small f (.inr i) _).mpr ?_⟩
    change FollowsColumnLayer f i (range line)
    refine ⟨(chainPIdeal Triangular.A).subset_small (columnBound_small (f i)) (fun _ m => sub m),
      almostSubset_of_subset sub,fun j lt => ?_⟩
    obtain ⟨N,late⟩ := eventually_atTop.mp (strict j i lt)
    apply ((finite_Iio N).image line).subset
    rintro _ ⟨⟨n,rfl⟩,hit⟩
    have le : f i n ≤ f j n := by simpa [line,columnBound] using hit
    exact ⟨n,lt_of_not_ge (fun h => (late n h).not_ge le),rfl⟩

/-- Every small set of the component lies almost inside its column or bound. -/
private theorem column_envelope (f : X → ℕ → ℕ) (a : ℕ ⊕ X) :
    ∃ U : Set ℕ, Triangular.W.Small (· ∈ U) ∧
      ∀ s : Set ℕ, (columnComponents f a).Small (· ∈ s) → AlmostSubset s U := by
  cases a with
  | inl j =>
    refine ⟨encodedColumn j,?_,fun s => (columnComponents_small f (.inl j) s).mp⟩
    exact columnComponents_le_W f (.inl j) _
      ((columnComponents_small f (.inl j) _).mpr (AlmostSubset.refl _))
  | inr i =>
    refine ⟨columnBound (f i),?_,fun s hs => ((columnComponents_small f (.inr i) s).mp hs).2.1⟩
    unfold Triangular.W
    apply generatedMod_mem
    exact columnBound_small (f i)

/-- All levels of the representing chains can be taken infinite and W-small. -/
theorem exists_column_chains (f : X → ℕ → ℕ) (count : ∀ i : X, (Iio i).Countable)
    (strict : ∀ i j, i < j → ∀ᶠ n in atTop, f i n < f j n) :
    ∃ A : ℕ ⊕ X → ℕ → Set ℕ, (∀ i, columnComponents f i = chainPIdeal (A i)) ∧
      (∀ i, Antitone (A i)) ∧
      ∀ i n, (A i n).Infinite ∧ Triangular.W.Small (· ∈ A i n) := by
  obtain ⟨B,dec,test⟩ := columnComponents_chains f count
  choose U small cover using column_envelope f
  let A (i : ℕ ⊕ X) (n : ℕ) := B i n ∩ U i
  have eq (i : ℕ ⊕ X) : columnComponents f i = chainPIdeal (A i) := by
    apply PcfProject.Ideal.ext
    intro p
    let s := {x | p x}
    change (columnComponents f i).Small (· ∈ s) ↔ (chainPIdeal (A i)).Small (· ∈ s)
    rw [chainPIdeal_small]
    constructor
    · intro hs n
      have sub := cover i s hs
      rw [test i] at hs
      exact ((chainPIdeal_small _ _).mp hs n).inter sub
    intro h
    rw [test i,chainPIdeal_small]
    exact fun n => (h n).trans (almostSubset_of_subset inter_subset_left)
  refine ⟨A,eq,fun i _ _ le => inter_subset_inter (dec i le) Subset.rfl,fun i n => ?_⟩
  obtain ⟨s,inf,hs⟩ := columnComponents_infinite f strict i
  rw [eq i] at hs
  exact ⟨((chainPIdeal_small _ _).mp hs n).infinite inf,
    Triangular.W.subset_small (small i) (fun _ m => m.2)⟩

end InfinitaryCombinatorics.MADTheory
