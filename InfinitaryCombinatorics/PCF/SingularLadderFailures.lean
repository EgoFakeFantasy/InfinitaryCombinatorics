import InfinitaryCombinatorics.PCF.SingularApproximation
import InfinitaryCombinatorics.PCF.LadderApproachability
import InfinitaryCombinatorics.PCF.ShelahGuessingLadders

/-!
# One ladder support for simultaneous failures

The stationary support is chosen before the sequence of approximation
schemes. Each scheme can use its own decomposition into narrow slices.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
open ShelahGuessing (Level CofinalIn)
universe u
variable {χ : Cardinal.{u}}

theorem CountableCoverFormula.ladder_obstruction (h : CountableCoverFormula.{u})
    (big : ℵ₁ ≤ χ) (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    (fail : ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁) :
    ∃ (S : Set (Level χ)) (A : Level χ → Set (Level χ)), IsStationary S ∧
      (∀ γ ∈ S, Order.cof (Iio γ) = ℵ₁ ∧ CofinalIn (A γ) γ ∧
        typeLT (A γ) = (ℵ₁ : Cardinal.{u}).ord) ∧
      (∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite) ∧
      (∀ T ⊆ S, ApproachabilitySmall T ↔ PcfProject.Nonstationary T) ∧
      ∀ E : Level χ → Level χ → Level χ → Set (Level χ), (∀ i, NarrowSlices (E i)) →
        PcfProject.Nonstationary {γ ∈ S | ∃ i < γ, EarlyApproximation (E i) γ} := by
  obtain ⟨S,A,stat,shape,ad⟩ := (h.ladders_iff_not_pr big small).mpr fail
  refine ⟨S,A,stat,shape,ad,fun _ sub =>
    approachabilitySmall_iff_ns_on_ladders shape ad big (h.meeting big) small sub,?_⟩
  intro E slices
  have avoid (i : Level χ) :
      ∃ C, IsClub C ∧ ClubAvoids {γ ∈ S | EarlyApproximation (E i) γ} C :=
    nonstationary_early_on_ladders shape ad big h.below_successor small (slices i)
  choose C club miss using avoid
  have inf := aleph0_lt_aleph_one.le.trans big
  have diag := diagonalClubHypothesis_of_small_initial_segments (ShelahGuessing.level_cof inf)
    (smallInitialSegments_ord_toType_of_isRegular (isRegular_succ inf))
  refine ⟨_,diag C club,?_⟩
  rintro γ hγ ⟨mem,i,hi,app⟩
  exact miss i γ (hγ i hi) ⟨mem,app⟩

end InfinitaryCombinatorics.PCF
