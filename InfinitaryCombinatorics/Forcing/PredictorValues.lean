import InfinitaryCombinatorics.Forcing.PredictorCountable
import InfinitaryCombinatorics.Forcing.CohenBounds

/-! Extract both cardinal values from a family with countable
prediction fibers and a bound on the number of Baire names. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Predictors
variable {B I : Type} [CompleteBooleanAlgebra B]

theorem values (real : I → ℕ → ℕ → B) (valid : ∀ i, PartitionName (real i))
    (few : ∀ p, PredictorName p → {i | predictsValue (real i) p ≠ ⊥}.Countable)
    (big : ℵ₁ ≤ #I) (names : #{v : ℕ → ℕ → B | PartitionName v} ≤ #I) :
    BoundingValue PartitionName PredictorName (predictsValue (B := B)) ℵ₁ ∧
    DominatingValue PartitionName PredictorName (predictsValue (B := B)) #I := by
  obtain ⟨S,size,escape⟩ := Cohen.one_outside big
  have upper : ∃ F : Set (ℕ → ℕ → B), #F ≤ ℵ₁ ∧ (∀ x ∈ F, PartitionName x) ∧
      ∀ p, PredictorName p → (⨅ x ∈ F, predictsValue x p) = ⊥ := by
    refine ⟨real '' S,mk_image_le.trans size,?_,?_⟩
    · rintro _ ⟨i,_,rfl⟩
      exact valid i
    intro p hp
    obtain ⟨i,hi,out⟩ := escape _ (few _ hp)
    exact bot_unique ((iInf_le_of_le (real i) (iInf_le _ (mem_image_of_mem _ hi))).trans_eq
      (Classical.byContradiction out))
  refine ⟨⟨upper,fun _ small => Predictors.small small⟩,?_,?_⟩
  · let X := {x : ℕ → ℕ → B | PartitionName x}
    choose p ok full using fun x : X => PredictorName.of_real x.property
    refine ⟨range p,mk_range_le.trans names,forall_mem_range.mpr ok,
      fun x hx => ?_⟩
    let i : X := ⟨x,hx⟩
    exact top_unique (le_iSup_of_le (p i)
      (le_iSup_of_le (mem_range_self i) (full i).ge))
  intro J small p hp
  obtain ⟨i,hi⟩ := Cohen.outside big small _ (fun j => few _ (hp j))
  exact ⟨_,valid i,fun j => Classical.byContradiction (hi j)⟩

end Predictors


end InfinitaryCombinatorics.Forcing
