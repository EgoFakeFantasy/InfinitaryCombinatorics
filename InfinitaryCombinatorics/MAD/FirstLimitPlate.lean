import InfinitaryCombinatorics.MAD.ParallelSegments
import InfinitaryCombinatorics.MAD.GapPlate
import InfinitaryCombinatorics.MAD.BelowFirstLimit
import InfinitaryCombinatorics.MAD.CompleteInitialSegment
import InfinitaryCombinatorics.PCF.SingularApproximation
import InfinitaryCombinatorics.PCF.TimedCofObstruction
import InfinitaryCombinatorics.PCF.WeakApproachability
import InfinitaryCombinatorics.Principles.ShelahGuessing.Lists

/-!
# Completely separable extensions at the successor of ℵ_ω

At 𝔟 = ℵ₁ and 𝔰 = ℵ_{ω+1} the one-row principle is equivalent to
local guessing at this successor. The implication to MAD extensions
then holds for every 𝔟 and every splitting number up to this endpoint.
Only the endpoint needs the local guessing assumption.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open ShelahGuessing (Level)
open scoped Ordinal
variable {B : Set (Set ℕ)}

private theorem first_limit_big : ℵ₁ ≤ ℵ_ (ω : Ordinal.{0}) :=
  aleph_one_le_iff.mpr (aleph0_lt_aleph.mpr Ordinal.omega0_pos)

/-- A failed local covering bound strictly below the first limit would
already supply a singular cardinal strictly below that limit. -/
theorem covers_below_first_limit (ρ : Cardinal.{0}) (lt : ρ < ℵ_ ω) (big : ℵ₀ < ρ) :
    countableCof ρ < Order.succ (ℵ_ ω) := by
  have reg := isRegular_succ (aleph0_le_aleph (ω : Ordinal.{0}))
  by_contra! bad
  obtain ⟨μ,_,sing,_,_,below⟩ := first_countableCof_obstruction reg
    (fun h => bad.not_gt (h ρ (lt.trans (Order.lt_succ _)) big))
  exact bad.not_gt (below ρ (lt.trans_le sing.aleph_omega0_le) big)

private theorem first_limit_meeting : ShelahGuessing.H ℵ₁ (ℵ_ (ω : Ordinal.{0})) :=
  meeting_of_local_countableCof first_limit_big covers_below_first_limit

theorem hasP_iff_first_limit_g (b : boundingNumber = ℵ₁)
    (s : R0.splittingNumber = Order.succ (ℵ_ ω)) :
    HasP ↔ ShelahGuessing.G (ℵ_ (ω : Ordinal.{0})) := by
  have reg : R0.splittingNumber.IsRegular := by
    rw [s]
    exact isRegular_succ (aleph0_le_aleph _)
  have high := (Order.lt_succ (ℵ_ (ω : Ordinal.{0}))).trans_eq s.symm
  have localRows (W : Set SIndex) (lt : #W < R0.splittingNumber) : Parallel W :=
    parallel_at_first_limit b high.le (Order.lt_succ_iff.mp (lt.trans_eq s))
  apply (hasP_iff_timedG b reg (first_limit_big.trans_lt high) localRows).trans
  exact (iff_of_eq (congrArg TimedG s)).trans timedG_succ

theorem hasP_iff_first_limit_pr (b : boundingNumber = ℵ₁)
    (s : R0.splittingNumber = Order.succ (ℵ_ ω)) :
    HasP ↔ ShelahGuessing.Pr R0.splittingNumber ℵ₁ := by
  rw [hasP_iff_first_limit_g b s,s]
  exact ShelahGuessing.g_iff_pr first_limit_big first_limit_meeting

/-- No restriction on 𝔟. The local assumption is invoked only at the
endpoint, when 𝔟 is the first uncountable cardinal and 𝔞 < 𝔰. -/
theorem extension_through_first_successor
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (localG : almostDisjointnessNumber < R0.splittingNumber →
      boundingNumber = ℵ₁ → R0.splittingNumber = Order.succ (ℵ_ ω) →
      ShelahGuessing.G (ℵ_ (ω : Ordinal.{0})))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  rcases s.eq_or_lt with eq | lt
  · rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with b | b
    · exact complete_under_P (fun small =>
        (hasP_iff_first_limit_g b.symm eq).mpr (localG small b.symm eq)) hb hc
    have low : (ω : Ordinal.{0}) < (ℵ₁ : Cardinal.{0}).ord :=
      lt_ord.mpr (Ordinal.card_omega0.trans_lt aleph0_lt_aleph_one)
    exact extension_of_splitting_le_aleph_omega_one b
      (s.trans (Order.succ_le_of_lt (aleph_lt_aleph.mpr low))) hb hc
  exact extension_below_first_limit_successor (by rw [← succ_aleph]; exact lt) hb hc

theorem extension_of_first_limit_pr
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (pr : ShelahGuessing.Pr (Order.succ (ℵ_ (ω : Ordinal.{0}))) ℵ₁)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_through_first_successor s (fun _ _ _ => pr.to_G) hb hc

theorem extension_of_first_limit_weak
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (w : ShelahGuessing.W (ℵ_ (ω : Ordinal.{0})))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_through_first_successor s
    (fun _ _ _ => w.to_G first_limit_big first_limit_meeting) hb hc

theorem extension_of_first_limit_lists
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (lists : ShelahGuessing.CoherentLists (ℵ_ (ω : Ordinal.{0})))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_first_limit_weak s (lists.to_W first_limit_big) hb hc

theorem extension_of_first_limit_approachability
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (app : ApproachabilitySmall {γ : Level (ℵ_ (ω : Ordinal.{0})) | Order.cof (Iio γ) = ℵ₁})
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_first_limit_weak s (weak_of_approachabilitySmall (aleph0_le_aleph _) app) hb hc

/-- The stationary failure is diagonal in the whole list of schemes.
Its support can depend on the chosen list. -/
theorem first_limit_extension_obstruction
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    R0.splittingNumber = Order.succ (ℵ_ ω) ∧ boundingNumber = ℵ₁ ∧
    almostDisjointnessNumber < R0.splittingNumber ∧
    ¬ ShelahGuessing.Pr R0.splittingNumber ℵ₁ ∧
    ¬ ShelahGuessing.W (ℵ_ (ω : Ordinal.{0})) ∧
    ¬ ShelahGuessing.CoherentLists (ℵ_ (ω : Ordinal.{0})) ∧
    ¬ WeakSquare (ℵ_ (ω : Ordinal.{0})) ∧
    ∀ F : Level (ℵ_ (ω : Ordinal.{0})) → Level (ℵ_ ω) → Level (ℵ_ ω) → Set (Level (ℵ_ ω)),
      (∀ i, NarrowSlices (F i)) →
      IsStationary {γ : Level (ℵ_ ω) | Order.cof (Iio γ) = ℵ₁ ∧
        ∀ i < γ, ¬ EarlyApproximation (F i) γ} := by
  have eq : R0.splittingNumber = Order.succ (ℵ_ ω) := by
    by_contra ne
    exact fail (extension_through_first_successor s (fun _ _ e => (ne e).elim) hb hc)
  have b : boundingNumber = ℵ₁ := by
    by_contra ne
    exact fail (extension_through_first_successor s (fun _ e _ => (ne e).elim) hb hc)
  have small : almostDisjointnessNumber < R0.splittingNumber := by
    by_contra ne
    exact fail (extension_through_first_successor s (fun h _ _ => (ne h).elim) hb hc)
  have noP : ¬ HasP := fun h => fail (complete_under_P (fun _ => h) hb hc)
  have noW : ¬ ShelahGuessing.W (ℵ_ (ω : Ordinal.{0})) :=
    fun w => fail (extension_of_first_limit_weak s w hb hc)
  have noLists : ¬ ShelahGuessing.CoherentLists (ℵ_ (ω : Ordinal.{0})) :=
    fun h => noW (h.to_W first_limit_big)
  exact ⟨eq,b,small,fun pr => noP ((hasP_iff_first_limit_pr b eq).mpr pr),noW,noLists,
    fun h => noLists (.of_weakSquare h),
    stationary_diagonal_not_early_of_not_W (aleph_one_le_iff.mp first_limit_big)
      covers_below_first_limit noW⟩

/-- Each eligible cut may choose its own earlier scheme. -/
theorem extension_of_first_limit_diagonal
    (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (F : Level (ℵ_ (ω : Ordinal.{0})) → Level (ℵ_ ω) → Level (ℵ_ ω) → Set (Level (ℵ_ ω)))
    (slices : ∀ i, NarrowSlices (F i))
    {C : Set (Level (ℵ_ (ω : Ordinal.{0})))} (club : IsClub C)
    (early : ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ → ∃ i < γ, EarlyApproximation (F i) γ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  by_contra fail
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := first_limit_extension_obstruction s hb hc fail
  refine (not_isStationary_iff.mpr ⟨C,club,?_⟩) (bad F slices)
  apply Set.disjoint_left.mpr
  intro γ hγ inC
  obtain ⟨i,lt,ok⟩ := early γ inC hγ.1
  exact hγ.2 i lt ok

end InfinitaryCombinatorics.MADTheory.ShelahPlate
