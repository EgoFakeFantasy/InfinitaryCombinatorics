import InfinitaryCombinatorics.Forcing.MillerTraceSamples
import InfinitaryCombinatorics.Forcing.MadMillerUnbounded
import InfinitaryCombinatorics.Forcing.Projection

/-!
# Reading countably many local covers

Boolean bookkeeping for Chodounský–Guzmán, Corollary 13. Repeat each
test at arbitrarily late addresses, so that an eventual bound gives
finite cutoffs for every row on one nonzero condition. The row union
need not be the top element.
-/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set

variable {B X : Type} [CompleteBooleanAlgebra B] {p : B}

/-- If no nonzero refinement can simultaneously truncate the rows of
a countable table to finite initial segments, a single name escapes
every old eventual bound on the original condition. -/
theorem escape_of_no_cutoffs [Nonempty X] [Countable X] (R : X → ℕ → B)
    (bad : ∀ q ≤ p, q ≠ ⊥ → ∀ h : X → ℕ,
      (∀ x, q ⊓ (⨆ i, R x i) ≤ ⨆ i ≤ h x, R x i) → False) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ g, p ≤ (leStar v (checkName B g))ᶜ := by
  obtain ⟨e,onto⟩ := exists_surjective_nat X
  choose j hj using onto
  let r (n : ℕ) := e (Nat.unpair n).1
  let U (n i : ℕ) := R (r n) i ⊔ (⨆ a, R (r n) a)ᶜ
  have full (n : ℕ) : (⨆ i, U n i) = ⊤ := by
    apply top_unique
    have l : (⨆ i, R (r n) i) ≤ ⨆ i, U n i :=
      iSup_le fun i => le_iSup_of_le i le_sup_left
    exact sup_compl_eq_top.ge.trans (sup_le l (le_iSup_of_le 0 le_sup_right))
  choose v sub allv sep using fun n => refine_cover (U n) (full n)
  have hv : PartitionName v := ⟨allv,sep⟩
  refine ⟨v,hv,fun g => ?_⟩
  rw [le_compl_iff_disjoint_right,disjoint_iff,leStar_ground_right hv]
  by_contra pos
  obtain ⟨k,hk⟩ := positive_inf_join pos
  let a (x : X) := Nat.pair (j x) k
  apply bad _ inf_le_left hk (g ∘ a)
  intro x
  have h : r (a x) = x := by simp [r,a,hj]
  have l : (⨅ n ≥ k, belowAt v n (g n)) ≤ belowAt v (a x) (g (a x)) :=
    iInf_le_of_le (a x) (iInf_le _ (Nat.right_le_pair _ _))
  refine (inf_le_inf_right _ (inf_le_right.trans l)).trans ?_
  rw [belowAt,event, iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun le => le_iSup_of_le i (le_iSup_of_le le ?_)
  have m := sub (a x) i
  unfold U at m
  rw [h] at m
  apply (inf_le_inf_right _ m).trans
  rw [inf_sup_right,compl_inf_eq_bot,sup_bot_eq]
  exact inf_le_left

end InfinitaryCombinatorics.Forcing.MadMiller
