import InfinitaryCombinatorics.Forcing.RandomSupport

/-! Count product events through a generating family of cylinders.
This works at singular κ as well when κ^ℵ₀ = κ. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

theorem size (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) : #(Algebra I) ≤ #I := by
  have base : #{s : Set (ℕ → Bool) | MeasurableSet s} ≤ 𝔠 := by
    have h := cardinal_measurableSet_le_continuum (s := range (natGeneratingSequence (ℕ → Bool)))
      (mk_range_le.trans (mk_nat.le.trans aleph0_le_continuum))
    rw [generateFrom_natGeneratingSequence] at h
    exact h
  have two : 2 ≤ #I := (natCast_lt_aleph0 (n := 2)).le.trans big
  have c : 𝔠 ≤ #I := (power_le_power_right two).trans_eq pow
  let D (i : I) := {s | MeasurableSet[coord i] s}
  have small (i : I) : #(D i) ≤ #I := by
    let e (s : {s : Set (ℕ → Bool) | MeasurableSet s}) := (fun x : Sample I => x i) ⁻¹' s.val
    have sub : D i ⊆ range e := by
      rintro s ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
    exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans (base.trans c))
  have gen : #{s | ∃ i : I, MeasurableSet[coord i] s} ≤ #I := by
    have e : {s | ∃ i : I, MeasurableSet[coord i] s} = ⋃ i, D i := by ext; simp [D]
    rw [e]
    exact (mk_iUnion_le _).trans ((mul_le_mul_right (ciSup_le' small) _).trans_eq (mul_eq_self big))
  have bound : #{s : Set (Sample I) | MeasurableSet s} ≤ #I := by
    have h := cardinal_measurableSet_le {s | ∃ i : I, MeasurableSet[coord i] s}
    rw [← measurableSpace_iSup_eq (coord (I := I))] at h
    exact h.trans ((power_le_power_right (max_le gen two)).trans_eq pow)
  have conditions : #(Poset (prob I)) ≤ #I :=
    (mk_le_mk_of_subset (show {s | MeasurableSet s ∧ prob I s ≠ 0} ⊆
      {s | MeasurableSet s} from fun _ hs => hs.1)).trans bound
  exact (ccc (prob I)).size.trans ((power_le_power_right
    ((add_le_add conditions (one_le_aleph0.trans big)).trans_eq (add_eq_self big))).trans_eq pow)

end Random.Product

end InfinitaryCombinatorics.Forcing
