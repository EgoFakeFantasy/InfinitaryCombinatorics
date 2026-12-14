import InfinitaryCombinatorics.Forcing.RandomPrediction
import InfinitaryCombinatorics.Forcing.RandomSeparation

/-! Simultaneously preserve the old bounding and dominating numbers
and separate the latter from the prediction number. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon Filter
open scoped ENNReal


theorem prediction_separation :
    ∃ I : Type, #I = 2 ^ 𝔠 ∧ dominatingNumber < #I ∧ Nontrivial (Algebra I) ∧
      ChainCondition ℵ₁ (Algebra I) ∧
      (∀ i j : I, i ≠ j →
        (⨆ n, (real i n ⊓ (real j n)ᶜ) ⊔ (real j n ⊓ (real i n)ᶜ)) = ⊤) ∧
      #(ℕ → Algebra I) ≤ #I ∧
      BoundingValue PartitionName PartitionName (leStar (B := Algebra I)) boundingNumber ∧
      DominatingValue PartitionName PartitionName (leStar (B := Algebra I)) dominatingNumber ∧
      BoundingValue PartitionName PredictorName (predictsValue (B := Algebra I)) ℵ₁ ∧
      DominatingValue PartitionName PredictorName (predictsValue (B := Algebra I)) #I := by
  obtain ⟨J,eq,lt,nt,cc,inj,cnt,b,d,_⟩ := separation
  have big : ℵ₁ ≤ #J := aleph_one_le_continuum.trans ((cantor _).le.trans eq.ge)
  have pow : #J ^ ℵ₀ = #J := by
    rw [eq,← power_mul,mul_eq_max aleph0_le_continuum le_rfl,
      max_eq_left aleph0_le_continuum]
  exact ⟨J,eq,lt,nt,cc,inj,cnt,b,d,prediction_values big pow⟩

end Random.Product


end InfinitaryCombinatorics.Forcing
