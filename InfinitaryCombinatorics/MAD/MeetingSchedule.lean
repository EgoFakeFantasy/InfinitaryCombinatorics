import InfinitaryCombinatorics.MAD.RealizeRows

/-!
# A local interval of meeting numbers gives Shelah's row principle

No hypothesis is used at the splitting number itself. The threshold
of the meeting families must be strictly smaller than 𝔟, so that a
sample of that size fits before an entire later plank.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

variable {θ : Cardinal.{0}}

theorem parallel_of_meeting (ht : θ < boundingNumber)
    (hs : boundingNumber < R0.splittingNumber)
    (hh : ∀ κ, boundingNumber ≤ κ → κ < R0.splittingNumber → ShelahGuessing.H θ κ)
    {μ : Cardinal.{0}} {Y : Set SIndex} (lo : boundingNumber ≤ μ)
    (hi : μ ≤ R0.splittingNumber) (a : InitialOrder Y μ) : Parallel Y := by
  refine wellFounded_lt.induction (C := fun μ : Cardinal.{0} => ∀ {Y : Set SIndex},
    boundingNumber ≤ μ → μ ≤ R0.splittingNumber → InitialOrder Y μ → Parallel Y)
    μ ?_ lo hi a
  intro μ ih Y lo hi a
  rcases lo.eq_or_lt with rfl | b
  · apply parallel_of_initial_hits ht
    intro i
    exact hitAt_of_meeting le_rfl (hh _ le_rfl hs)
      ((mk_le_mk_of_subset inter_subset_left).trans_eq a.1)
  obtain ⟨P⟩ := variable_planks_exist b a
  have lt (i : P.roots) : P.size i.val < μ := (P.smaller i.val i.property).trans_eq a.1
  apply parallel_of_planks P ht
  · intro i
    have l := P.lower i.val i.property
    exact hitAt_of_meeting l (hh _ l ((lt i).trans_le hi)) (P.prefix_le i.val i.property)
  · intro i
    exact ih _ (lt i) (P.lower i.val i.property) ((lt i).le.trans hi) (P.full _ i.property)

theorem hasP_of_meeting (ht : θ < boundingNumber) (hs : boundingNumber < R0.splittingNumber)
    (hh : ∀ κ, boundingNumber ≤ κ → κ < R0.splittingNumber → ShelahGuessing.H θ κ) :
    HasP := by
  apply parallel_to_P hs
  apply parallel_of_meeting ht hs hh hs.le le_rfl
  refine ⟨by rw [mk_univ,mk_ord_toType],?_⟩
  intro i _
  rw [univ_inter]
  exact lt_ord.mp (Ordinal.typein_lt_self i)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
