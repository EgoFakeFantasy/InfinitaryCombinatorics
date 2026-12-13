import InfinitaryCombinatorics.Forcing.CohenSplitting

/-! A concrete Boolean separation with no hypothesis on the ground
continuum. Use 2^ℵ₁ coordinates so the countable power closes. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

theorem separation :
    ∃ I : Type, #I = 2 ^ ℵ₁ ∧ ℵ₁ < #I ∧ Nontrivial (Algebra I) ∧
      ChainCondition ℵ₁ (Algebra I) ∧
      (∀ i j : I, i ≠ j → sameReal (row i) (row j) = ⊥) ∧
      #{v : ℕ → ℕ → Algebra I | PartitionName v} ≤ #I ∧
      BoundingValue PartitionName PartitionName (leStar (B := Algebra I)) ℵ₁ ∧
      DominatingValue PartitionName PartitionName (leStar (B := Algebra I)) #I ∧
      DominatingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) ℵ₁ ∧
      BoundingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) #I := by
  let I := Set (ℵ₁ : Cardinal).ord.ToType
  have eq : #I = 2 ^ ℵ₁ := by simp only [I,mk_set,mk_ord_toType]
  have big : ℵ₁ < #I := (cantor _).trans_eq eq.symm
  have pow : #I ^ ℵ₀ = #I := by
    rw [eq,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,
      max_eq_left aleph0_lt_aleph_one.le]
  exact ⟨I,eq,big,inferInstance,ccc _,(continuum big.le pow).1,(continuum big.le pow).2,
    bounding big.le,dominating big.le pow,splitting big.le,reaping big.le pow⟩

end Cohen

end InfinitaryCombinatorics.Forcing
