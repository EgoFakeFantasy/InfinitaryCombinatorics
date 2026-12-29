import InfinitaryCombinatorics.MAD.DensityPackets
import InfinitaryCombinatorics.MAD.CantorDecisions

/-!
# Density-zero AD extensions from ordinary positive convergence

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD families*,
Corollary 52. The simultaneous decisions needed by the proof follow from
Cantor FinBW. The Fσ statements at the end retain the original API.
Even an infinite positive fibre of the proposed Katětov map is allowed.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

namespace CantorFinBW

/-- One simultaneous positive set. The image can be finite if a
singleton already refutes the proposed reduction. -/
theorem sparse_image (h : CantorFinBW J) (hj : Admissible J) (f : ℕ → ℕ)
    (hc : A.Countable) (hs : ∀ a ∈ A, J.Small (· ∈ (f ⁻¹' a : Set ℕ))) :
    ∃ b : Set ℕ, densityZero.Small (· ∈ b) ∧ b ∈ Orthogonal A ∧ Positive J (f ⁻¹' b) := by
  classical
  choose P sp cov using fun n => SparsePackets.rows (Nat.succ_pos n)
  let R (n i : ℕ) := P n ⟨i % (n+1),Nat.mod_lt _ n.succ_pos⟩
  let D := fun x : ℕ => f ⁻¹' R x.unpair.1 x.unpair.2
  obtain ⟨s,hp,ho,hd⟩ := h.decide_avoiding hj D (hc.image (fun a => f ⁻¹' a))
    (by rintro _ ⟨a,ha,rfl⟩;exact hs a ha)
  refine ⟨f '' s,SparsePackets.zero ?_,?_,fun b => hp (J.subset_small b
    (fun i hi => show f i ∈ f '' s from ⟨i,hi,rfl⟩))⟩
  · intro k
    have piece : ∃ i, (s ∩ f ⁻¹' P k i).Infinite := by
      by_contra! fin
      apply hp
      apply hj.finite_small
      have u : (⋃ i ∈ (univ : Set (Fin (k+1))), s ∩ f ⁻¹' P k i).Finite :=
        finite_univ.biUnion fun i _ => fin i
      refine u.subset ?_
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show f x ∈ ⋃ i, P k i by rw [cov];trivial)
      exact mem_iUnion₂.mpr ⟨i,mem_univ _,hx,hi⟩
    obtain ⟨i,hi⟩ := piece
    have d := hd (Nat.pair k i.val)
    have eq : D (Nat.pair k i.val) = f ⁻¹' P k i := by
      unfold D
      rw [Nat.unpair_pair]
      change f ⁻¹' R k i.val = _
      unfold R
      exact congrArg (fun n => f ⁻¹' P k n) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    rw [eq] at d
    obtain ⟨M,bound⟩ := ((d.resolve_right hi).image f).bddAbove
    have inside : (f '' s \ Iio (max k (M+1))) ⊆ P k i := by
      rintro _ ⟨⟨x,hx,rfl⟩,large⟩
      by_contra bad
      exact large ((bound (mem_image_of_mem f (show x ∈ s \ f ⁻¹' P k i from
        ⟨hx,bad⟩))).trans_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
    exact ⟨_,le_max_left k (M+1),fun x a y b l => (Nat.le_succ _).trans
      (sp k i x (inside a) y (inside b) l)⟩
  intro a ha
  refine ((ho _ (mem_image_of_mem _ ha)).image f).subset ?_
  rintro _ ⟨⟨i,hi,rfl⟩,m⟩
  exact ⟨i,⟨hi,m⟩,rfl⟩

theorem not_densityZero (h : CantorFinBW J) (hj : Admissible J) : ¬ Katetov densityZero J := by
  rintro ⟨f,sub⟩
  obtain ⟨b,sm,_,pos⟩ := h.sparse_image hj f (countable_empty (α := Set ℕ)) (by simp)
  exact pos (sub b sm)

/-- The extension step, with the same f and the given seed. -/
theorem density_extension (h : CantorFinBW J) (hj : Admissible J) (f : ℕ → ℕ)
    (ha : ADFamily A) (hc : A.Countable) (hs : SmallFamily densityZero A) :
    ∃ B, A ⊆ B ∧ B.Countable ∧ ADFamily B ∧ SmallFamily densityZero B ∧
      ∃ b : Set ℕ, InIdeal B b ∧ Positive J (f ⁻¹' b) := by
  by_cases old : ∀ a ∈ A, J.Small (· ∈ (f ⁻¹' a : Set ℕ))
  · obtain ⟨b,small,ortho,pos⟩ := h.sparse_image hj f hc old
    by_cases fin : b.Finite
    · exact ⟨A,Subset.rfl,hc,ha,hs,b,inIdeal_of_finite _ fin,pos⟩
    exact ⟨insert b A,subset_insert _ _,hc.insert b,ad_insert_orthogonal ha fin ortho,
      by rintro _ (rfl|e); exact small; exact hs _ e,
      b,inIdeal_of_mem (mem_insert _ _),pos⟩
  push Not at old
  obtain ⟨a,ha',bad⟩ := old
  exact ⟨A,Subset.rfl,hc,ha,hs,a,inIdeal_of_mem ha',bad⟩

end CantorFinBW

namespace FSigma

theorem sparse_image (h : FSigma J) (hj : Admissible J) (f : ℕ → ℕ)
    (hc : A.Countable) (hs : ∀ a ∈ A, J.Small (· ∈ (f ⁻¹' a : Set ℕ))) :
    ∃ b : Set ℕ, densityZero.Small (· ∈ b) ∧ b ∈ Orthogonal A ∧ Positive J (f ⁻¹' b) :=
  (h.cantorFinBW hj.1).sparse_image hj f hc hs

theorem not_densityZero (h : FSigma J) (hj : Admissible J) : ¬ Katetov densityZero J :=
  (h.cantorFinBW hj.1).not_densityZero hj

theorem density_extension (h : FSigma J) (hj : Admissible J) (f : ℕ → ℕ)
    (ha : ADFamily A) (hc : A.Countable) (hs : SmallFamily densityZero A) :
    ∃ B, A ⊆ B ∧ B.Countable ∧ ADFamily B ∧ SmallFamily densityZero B ∧
      ∃ b : Set ℕ, InIdeal B b ∧ Positive J (f ⁻¹' b) :=
  (h.cantorFinBW hj.1).density_extension hj f ha hc hs

end FSigma
end InfinitaryCombinatorics.SetIdeal
