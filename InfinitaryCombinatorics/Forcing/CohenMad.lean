import InfinitaryCombinatorics.Forcing.CohenTight
import InfinitaryCombinatorics.Forcing.MadNames
import InfinitaryCombinatorics.Forcing.CohenSeparation
import InfinitaryCombinatorics.MAD.Tight

/-! The Cohen separation of almost disjointness and domination.
The upper witness is the ground tight MAD construction under CH.
The lower bound applies to new countable families as well. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen
open MADTheory

theorem mad_of_tight (I : Type) {A : Set (Set ℕ)} (h : Tight A) (size : #A ≤ ℵ₁) :
    MADValue (Completion (Poset I)) ℵ₁ := by
  refine ⟨⟨A,fun a => checkSubset _ a.val,infinite_coe_iff.mpr h.1.1,size,
    ground_ad h.1.2,fun v hv => ?_⟩,fun _ => countable_ad_escape⟩
  have eq := preserves_mad h hv
  simp only [finiteOn_eq,meetValue] at eq
  exact eq

theorem mad (I : Type) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    MADValue (Algebra I) ℵ₁ := by
  obtain ⟨lo,ba,hi⟩ := almostDisjointness_bounds
  obtain ⟨A,h,_,_,size⟩ := tight_of_b_eq_c (le_antisymm (ba.trans hi) (ch.le.trans lo))
  exact mad_of_tight _ h (size.trans ch).le

theorem mad_separation (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ I : Type, #I = 2 ^ ℵ₁ ∧ ℵ₁ < #I ∧ Nontrivial (Algebra I) ∧
      ChainCondition ℵ₁ (Algebra I) ∧
      (∀ i j : I, i ≠ j → sameReal (row i) (row j) = ⊥) ∧
      #{v : ℕ → ℕ → Algebra I | PartitionName v} ≤ #I ∧
      MADValue (Algebra I) ℵ₁ ∧
      DominatingValue PartitionName PartitionName (leStar (B := Algebra I)) #I := by
  obtain ⟨I,size,big,nt,cc,inj,count,_,dom,_⟩ := separation
  exact ⟨I,size,big,nt,cc,inj,count,mad I ch,dom⟩

end Cohen

end InfinitaryCombinatorics.Forcing
