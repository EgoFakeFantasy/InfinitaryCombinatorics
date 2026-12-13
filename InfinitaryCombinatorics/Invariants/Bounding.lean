import InfinitaryCombinatorics.Characteristics
import Mathlib.Data.Finset.Max

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

/-- Eventual domination, with a separate threshold for each function. -/
def EventuallyLE (f g : ℕ → ℕ) : Prop := ∃ N, ∀ n ≥ N, f n ≤ g n

/-- Every family of functions indexed by U has a common eventual bound. -/
def Bounding (U : Set (Set ℕ)) : Prop :=
  ∀ f : U → ℕ → ℕ, ∃ g : ℕ → ℕ, ∀ a, EventuallyLE (f a) g

/-- Equality of sets outside a finite initial interval. -/
def EventuallyEqual (s t : Set ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, n ∈ s ↔ n ∈ t

lemma infinite_tail_point {s : Set ℕ} (hs : s.Infinite) (k : ℕ) :
    ∃ x ∈ s, k ≤ x := by
  by_contra h
  push Not at h
  exact hs ((finite_lt_nat k).subset (fun x hx => h x hx))

/-- Weak separation uses infinite/finite intersection, not almost containment. -/
def WeaklySeparable (A : Set (Set ℕ)) : Prop :=
  ∀ B ⊆ A, ∃ X : Set ℕ, ∀ a ∈ A, (a ∩ X).Infinite ↔ a ∈ B

def unboundedCardinals : Set Cardinal :=
  {κ | ∃ F : Set (ℕ → ℕ), (¬ ∃ g, ∀ f ∈ F, EventuallyLE f g) ∧ #F = κ}

noncomputable def boundingNumber : Cardinal := sInf unboundedCardinals

lemma unboundedCardinals_nonempty : unboundedCardinals.Nonempty := by
  refine ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, ?_, rfl⟩
  rintro ⟨g,hg⟩
  obtain ⟨N,hN⟩ := hg (fun n => g n+1) (mem_univ _)
  have hh : g N+1 ≤ g N := hN N le_rfl
  omega

lemma bounding_of_card_lt {U : Set (Set ℕ)} (h : #U < boundingNumber) : Bounding U := by
  intro f
  have hb : ∃ g, ∀ v ∈ range f, EventuallyLE v g := by
    by_contra hn
    have hc : boundingNumber ≤ #(range f) := csInf_le' ⟨range f,hn,rfl⟩
    exact (not_le_of_gt h) (hc.trans Cardinal.mk_range_le)
  obtain ⟨g,hg⟩ := hb
  exact ⟨g,fun a => hg (f a) (mem_range_self a)⟩

/-- The cardinal of the least AD family with a nonseparable cut.
Existence of such a cut and the comparison with b are separate obligations. -/
def nonseparableCardinals : Set Cardinal :=
  {κ | ∃ A : Set (Set ℕ), ADFamily A ∧ ¬ WeaklySeparable A ∧ #A = κ}

noncomputable def almostDisjointSeparationNumber : Cardinal := sInf nonseparableCardinals

lemma weaklySeparable_of_card_lt {A : Set (Set ℕ)} (hA : ADFamily A)
    (h : #A < almostDisjointSeparationNumber) : WeaklySeparable A := by
  by_contra hn
  exact (not_le_of_gt h) (csInf_le' ⟨A,hA,hn,rfl⟩)

lemma countable_functions_bounded {F : Set (ℕ → ℕ)} (hF : F.Countable) :
    ∃ g, ∀ f ∈ F, EventuallyLE f g := by
  classical
  obtain ⟨e, he⟩ := countable_iff_exists_subset_range.mp hF
  refine ⟨fun n => (Finset.range (n + 1)).sup (fun i => e i n), ?_⟩
  intro f hf
  obtain ⟨i, rfl⟩ := he hf
  exact ⟨i, fun n hn => Finset.le_sup (f := fun j => e j n) (Finset.mem_range.mpr (by omega))⟩

lemma aleph0_lt_boundingNumber : ℵ₀ < boundingNumber := by
  obtain ⟨F, hF, hc⟩ := csInf_mem unboundedCardinals_nonempty
  change ℵ₀ < sInf unboundedCardinals
  rw [← hc]
  by_contra hn
  exact hF (countable_functions_bounded (Cardinal.le_aleph0_iff_set_countable.mp (le_of_not_gt hn)))

end InfinitaryCombinatorics.Invariants
