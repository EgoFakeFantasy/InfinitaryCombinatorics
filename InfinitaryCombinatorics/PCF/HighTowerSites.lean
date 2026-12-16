import InfinitaryCombinatorics.PCF.LocalCofinalSites

/-!
# Collecting high countable sites on a single ambient club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
def highCountableSites (k b : Point δ → Cardinal.{u}) (A : Set (Point δ)) : Set (Point δ) :=
  {j ∈ A | Order.cof (Iio j) = ℵ₀ ∧ omegaSquareStep (k j) < b j}

theorem highCountableSites.above (hj : j ∈ highCountableSites k b A) :
    horizontalRow k 0 j < b j := by
  have hle : omegaStep (omegaStep (k j)) ≤ omegaSquareStep (k j) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k j)) Cardinal.bddAbove_of_small 2
  exact ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt hj.2.2

/-- Only in the complementary branch do we remove a nonstationary set.
The witness A is global, not chosen separately for each later cut. -/
theorem RecurrentPrefixTower.countable_alternative (q : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    PcfProject.Stationary {i ∈ T | Order.cof (Iio i) = ℵ₀ ∧ b i ∉ range (horizontalRow k 0)} ∨
    ∃ A ⊆ StrictLimitPoints T, IsClub A ∧
      ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → b i ∈ range (horizontalRow k 0) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨L,hL,hl⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  refine ⟨StrictLimitPoints T ∩ L,inter_subset_left,
    (strictLimitPoints_isClub hcf q.club.isCofinal).inter hcf hL,?_⟩
  intro i hi hs
  by_contra h
  exact hl i hi.2 ⟨strictLimitPoints_subset_of_dirSupClosed q.club.dirSupClosed hi.1,hs,h⟩

end InfinitaryCombinatorics.PCF
