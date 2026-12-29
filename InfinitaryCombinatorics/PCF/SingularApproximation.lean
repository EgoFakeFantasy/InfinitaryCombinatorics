import InfinitaryCombinatorics.PCF.SingularWeakCover
import InfinitaryCombinatorics.PCF.TimedGraphs
import InfinitaryCombinatorics.PCF.ShelahGuessingLocal

/-!
# Approximations at the successor of a countable-cofinality singular

Only smaller bases enter the covering hypothesis. Under a failure of
local guessing, any sequence of approximation schemes has stationarily
many points at which every earlier scheme fails.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
open ShelahGuessing (Level)
universe u
variable {χ : Cardinal.{u}} {E : Level χ → Level χ → Set (Level χ)}

theorem CountableCoverFormula.below_successor (h : CountableCoverFormula.{u})
    (ρ : Cardinal.{u}) (lt : ρ < χ) (big : ℵ₀ < ρ) :
    countableCof ρ < Order.succ χ := by
  rw [h ρ big]
  split
  · exact Order.succ_lt_succ lt
  exact lt.trans (Order.lt_succ _)

theorem CountableCoverFormula.weak_of_early (h : CountableCoverFormula.{u})
    (hs : χ.IsSingular) (cf : χ.ord.cof = ℵ₀)
    (width : ∀ ξ, ∃ κ < χ, ∀ p, #(E ξ p) ≤ κ)
    {B : Set (Level χ)} (club : IsClub B)
    (requests : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation E γ) :
    ShelahGuessing.W χ := by
  have big := cf.symm.trans_lt hs.cof_ord_lt
  exact weak_of_slices big h.below_successor (narrowSlices_of_rows big cf width) club requests

theorem ShelahStrong.pr_of_early (h : ShelahStrong.{u})
    (hs : χ.IsSingular) (cf : χ.ord.cof = ℵ₀)
    (width : ∀ ξ, ∃ κ < χ, ∀ p, #(E ξ p) ≤ κ)
    {B : Set (Level χ)} (club : IsClub B)
    (requests : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation E γ) :
    ShelahGuessing.Pr (Order.succ χ) ℵ₁ :=
  h.pr_of_W (aleph_one_le_iff.mpr (cf.symm.trans_lt hs.cof_ord_lt))
    (h.countable_formula.weak_of_early hs cf width club requests)

/-- Merge the tables only after each approximation scheme has chosen
its own slices. Diagonal intersection keeps earlier schemes valid on
a common club. -/
theorem stationary_diagonal_not_early_of_not_W (big : ℵ₀ < χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (fail : ¬ ShelahGuessing.W χ)
    (F : Level χ → Level χ → Level χ → Set (Level χ))
    (slices : ∀ i, NarrowSlices (F i)) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧
      ∀ i < γ, ¬ EarlyApproximation (F i) γ} := by
  by_contra bad
  obtain ⟨B,hB,miss⟩ := not_isStationary_iff.mp bad
  choose D C card club read using fun i => weak_tables_of_slices big small (slices i)
  have reg := isRegular_succ big.le
  have hu := big.trans (Order.lt_succ χ)
  have inf : ℵ₀ ≤ #(Level χ) := hu.le.trans_eq (mk_ord_toType _).symm
  let rows (α : Level χ) := range (fun q : Iic α × Iic α => D q.1.val q.2.val)
  have few (α) : #(rows α) < Order.succ χ := by
    have seg : #(Iic α) < Order.succ χ :=
      (mk_Iic_lt α (by simp [Level,ShelahGuessing.Point]) inf).trans_eq (mk_ord_toType _)
    apply mk_range_le.trans_lt
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hu.le seg seg
  obtain ⟨T,U,sizes,hU,early⟩ := ShelahGuessing.enumerate_lists reg hu rows few
  have hc := ShelahGuessing.level_cof big.le
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular reg)
  apply fail
  refine ⟨T,_,sizes,(hB.inter hc hU).inter hc (diag C club),?_⟩
  rintro γ ⟨⟨b,u⟩,c⟩ cf
  have existsEarly : ∃ i < γ, EarlyApproximation (F i) γ := by
    by_contra none
    exact Set.disjoint_left.mp miss ⟨cf,fun i hi app => none ⟨i,hi,app⟩⟩ b
  obtain ⟨i,hi,app⟩ := existsEarly
  obtain ⟨A,cof,hit⟩ := read i γ (c i hi) (aleph0_lt_aleph_one.trans_eq cf.symm) app
  refine ⟨A,cof,?_⟩
  intro Y sub cnt
  obtain ⟨j,hj,below,inc⟩ := hit Y sub cnt
  have mem : D i j ∈ rows (max i j) :=
    ⟨(⟨i,mem_Iic.mpr (le_max_left _ _)⟩,⟨j,mem_Iic.mpr (le_max_right _ _)⟩),rfl⟩
  obtain ⟨k,hk,eq⟩ := early γ u _ (max_lt hi hj) _ mem (card i j)
  refine ⟨k,hk,?_⟩
  rw [eq]
  exact ⟨below,inc⟩

/-- No common bound on the widths across schemes or rows is required. -/
theorem stationary_diagonal_not_early (big : ℵ₀ < χ) (cf : χ.ord.cof = ℵ₀)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (fail : ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁)
    (F : Level χ → Level χ → Level χ → Set (Level χ))
    (width : ∀ i ξ, ∃ κ < χ, ∀ p, #(F i ξ p) ≤ κ) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧
      ∀ i < γ, ¬ EarlyApproximation (F i) γ} := by
  have le := aleph_one_le_iff.mpr big
  exact stationary_diagonal_not_early_of_not_W big small
    (fun h => fail (h.pr le (meeting_of_local_countableCof le small))) F
    (fun i => narrowSlices_of_rows big cf (width i))

/-- A fixed pool of bounded graphs misses a stationary set of requests,
even when all short lengths are allowed. -/
theorem stationary_no_prefix_graphs_succ (big : ℵ₀ < χ) (cf : χ.ord.cof = ℵ₀)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (fail : ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁)
    {F : Set (Set (Level χ × Level χ))}
    (size : ∀ α : Level χ, #{G ∈ F | G ⊆ Iic α ×ˢ Iic α} < Order.succ χ) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ¬ HasPrefixGraphs F γ} := by
  obtain ⟨R,C,unique,club,read⟩ := early_of_prefix_graphs (isRegular_succ big.le)
    (big.trans (Order.lt_succ _)) size
  have slices : NarrowSlices R := narrowSlices_of_rows big cf
    (fun ξ => ⟨1,one_lt_aleph0.trans big,fun p => mk_le_one_iff_set_subsingleton.mpr (unique ξ p)⟩)
  have stat := stationary_not_early_of_not_pr (aleph_one_le_iff.mpr big) small fail slices
  intro B hB
  obtain ⟨γ,⟨cof,miss⟩,hγ,hC⟩ := stat (hB.inter (ShelahGuessing.level_cof big.le) club)
  exact ⟨γ,⟨cof,fun h => miss (read γ hC (aleph0_lt_aleph_one.trans_eq cof.symm) h)⟩,hγ⟩

end InfinitaryCombinatorics.PCF
