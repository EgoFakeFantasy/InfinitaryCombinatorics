import InfinitaryCombinatorics.MAD.PositiveKernelTest

/-!
# No completely Baire parametrization of an infinite MAD family

Openness of the positive coordinate tests suffices. More generally,
the outputs can be arbitrary sets whose traces on a fixed positive
domain are covered modulo finite by finite subfamilies of A.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal TopologicalSpace

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  {A : Set (Set ℕ)} {Z : Set ℕ} {D : X → Set ℕ}

theorem avoid_open_family (ha : ADFamily A)
    (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    (hz : ¬ InIdeal A Z) (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, InIdeal A (D p ∩ Z)) :
    ∃ Y ⊆ Z, ¬ InIdeal A Y ∧ ∀ p, (Y ∩ D p).Finite := by
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have pos : Positive (generatedMod (PcfProject.Ideal.finiteSet ℕ) A) Z := by
    rw [generatedMod_fin]
    exact hz
  have small (p) : (generatedMod (PcfProject.Ideal.finiteSet ℕ) A).Small
      (· ∈ (D p ∩ Z : Set ℕ)) := by
    rw [generatedMod_fin]
    exact hs p
  obtain ⟨Y,sub,py,out⟩ := ((adMod_fin _).mpr ha).avoid_open_traces
    finiteSet_presentation hj hb pos op small
  rw [generatedMod_fin] at py
  exact ⟨Y,sub,py,out⟩

theorem not_mad_of_open_family (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    (op : ∀ n, IsOpen {p | n ∈ D p}) (eq : range D = A) : ¬ MAD A := by
  intro hm
  have hz : ¬ InIdeal A univ := (generated_admissible hm.1).1
  obtain ⟨Y,_,hy,miss⟩ := avoid_open_family hm.1.2 hb hz op (fun p =>
    (inIdeal_of_mem (show D p ∈ A from eq ▸ mem_range_self _)).mono inter_subset_left)
  obtain ⟨a,ma,h⟩ := hm.2 Y (fun t => hy (inIdeal_of_finite _ t))
  rw [← eq] at ma
  obtain ⟨p,rfl⟩ := ma
  exact h (miss p)

end InfinitaryCombinatorics.MADTheory
