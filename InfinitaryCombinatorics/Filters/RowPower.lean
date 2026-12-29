import InfinitaryCombinatorics.Filters.Constructions
import InfinitaryCombinatorics.Filters.Points

/-!
# Countably many copies of an ideal, with no exceptional rows

Transport the existing product {∅} ⊗ J to ω. Keeping the bijection as
an argument lets all the reduction statements use different codings.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal

variable (e : ℕ ≃ ℕ × ℕ) (J K : SetIdeal ℕ)

def rowPower : SetIdeal ℕ := (product (emptyOnly ℕ) J).pushforward e.symm

theorem rowPower_small (s : Set ℕ) :
    (rowPower e J).Small (· ∈ s) ↔ ∀ i : ℕ, J.Small (fun j => e.symm (i,j) ∈ s) :=
  ⟨fun h i => of_not_not (h i),fun h i hn => hn (h i)⟩

theorem rowPower_column (s : Set ℕ) :
    (rowPower e J).Small (fun n => (e n).2 ∈ s) ↔ J.Small (· ∈ s) := by
  refine (rowPower_small e J {n | (e n).2 ∈ s}).trans ?_
  simp only [mem_ofPred_eq, Equiv.apply_symm_apply, forall_const]

/-- The column projection recovers the original ideal for arbitrary J.
Its fibres are infinite. The finite-to-one version needs small singletons. -/
theorem rowPower_rk : RudinKeisler J (rowPower e J) :=
  ⟨fun x => (e x).2,PcfProject.Ideal.ext fun s => rowPower_column e J {i | s i}⟩

theorem rowPower_le_iff :
    PcfProject.Ideal.Le (rowPower e J) (rowPower e K) ↔ PcfProject.Ideal.Le J K := by
  refine ⟨fun h p hp => (rowPower_column e K {i | p i}).mp
    (h _ ((rowPower_column e J {i | p i}).mpr hp)),fun h p hp => ?_⟩
  exact (rowPower_small e K {i | p i}).mpr fun i =>
    h _ ((rowPower_small e J {i | p i}).mp hp i)

theorem rowPower_injective : Function.Injective (rowPower e) := by
  intro A B h
  apply PcfProject.Ideal.ext
  intro p
  exact (rowPower_column e A {i | p i}).symm.trans
    (by rw [h]; exact rowPower_column e B {i | p i})

theorem rowPower_admissible {I : SetIdeal ℕ} (h : Admissible I) :
    Admissible (rowPower e I) := by
  refine ⟨fun bad => h.1 ((rowPower_small e I univ).mp bad 0),fun x => ?_⟩
  refine (rowPower e I).subset_small
    ((rowPower_column e I {(e x).2}).mpr (h.2 _)) ?_
  rintro i (rfl : i = x)
  rfl

end InfinitaryCombinatorics.SetIdeal
