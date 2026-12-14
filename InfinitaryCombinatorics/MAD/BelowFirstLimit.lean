import InfinitaryCombinatorics.MAD.RealizeRows

/-!
# Completely separable extensions below the first limit aleph

An application of the finite-aleph table theorem. The threshold
bounds the splitting number, not the continuum. The splitting number cannot
equal the first limit aleph. No claim is made here at its successor.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

theorem extension_below_aleph_omega (l : R0.splittingNumber < ℵ_ ω)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  complete_under_P (fun a =>
    meeting_below_aleph_omega (boundingNumber_le_almostDisjointnessNumber.trans_lt a) l) hb hc

theorem extension_no_complete_implies
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (none : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A) :
    almostDisjointnessNumber < R0.splittingNumber ∧ ¬ HasP ∧ ℵ_ ω ≤ R0.splittingNumber := by
  have a := lt_of_not_ge fun sa => none (completely_separable_extension_of_s_le_a sa hb hc)
  have b := boundingNumber_le_almostDisjointnessNumber.trans_lt a
  have h : ¬ HasP := by
    intro p
    obtain ⟨A,m,c,_⟩ := shelah_extension b p hb hc
    exact none ⟨A,m,c⟩
  exact ⟨a,h,le_of_not_gt fun l => h (meeting_below_aleph_omega b l)⟩

theorem family_below_aleph_omega (l : R0.splittingNumber < ℵ_ ω) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨B,h,c⟩ := countable_seed
  obtain ⟨A,_,t⟩ := extension_below_aleph_omega l h c
  exact ⟨A,t⟩

theorem splitting_avoids_aleph_omega : R0.splittingNumber ≠ ℵ_ ω := by
  intro h
  have point (n : ℕ) : ∃ t : SIndex, #(Iio t) = ℵ_ (n : Ordinal) := by
    have k : ℵ_ (n : Ordinal) < R0.splittingNumber :=
      (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)).trans_eq h.symm
    obtain ⟨t,e⟩ := Ordinal.typein_surj ((· < ·) : SIndex → SIndex → Prop)
      ((ord_lt_ord.mpr k).trans_eq (Ordinal.type_toType _).symm)
    exact ⟨t,(congrArg Ordinal.card e).trans (card_ord _)⟩
  choose p hp using point
  obtain ⟨i,b⟩ := split_index_bound p
  have l (n : ℕ) : ℵ_ (n : Ordinal) ≤ #(Iio i) :=
    (hp n).ge.trans (mk_le_mk_of_subset (Iio_subset_Iio (b n).le))
  have d : #(Iio i) < ℵ_ ω := (lt_ord.mp (Ordinal.typein_lt_self i)).trans_eq h
  obtain ⟨a,e⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans (l 0))
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp (e.trans_lt d))
  have s := (l (Nat.succ n)).trans_eq e.symm
  rw [Nat.cast_succ,← succ_aleph] at s
  exact (Order.lt_succ _).not_ge s

theorem extension_below_first_limit_successor (l : R0.splittingNumber < ℵ_ (ω+1))
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  rw [← succ_aleph] at l
  exact extension_below_aleph_omega
    ((Order.lt_succ_iff.mp l).lt_of_ne splitting_avoids_aleph_omega) hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate
