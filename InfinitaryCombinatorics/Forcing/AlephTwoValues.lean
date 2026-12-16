import InfinitaryCombinatorics.Forcing.ProjectedSupport
import InfinitaryCombinatorics.Forcing.LongLaverLocalizer

/-! At ω₂, ground CH turns the stage size bound into a strict inequality. A projection onto the
two-step order over each truncation provides the relevant successor. -/
namespace InfinitaryCombinatorics.Forcing
open Set Cardinal

namespace LongLimit

variable {Q : Type} [Preorder Q] {P : (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType → Type} [∀ i, Preorder (P i)]
  {π : ∀ i, Q → P i} {ρ : ∀ i j, i < j → P j → P i}

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proj : ∀ i, IsProjection (π i)) (cut : ∀ i j l, IsProjection (ρ i j l))
    (comm : ∀ i j l q, ρ i j l (π j q) = π i q)
    (size : ∀ i, #(P i) ≤ 𝔠)
    (last : ∀ p : Q, ∃ s : Set (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType, s.Countable ∧
      ∀ i, (∀ j ∈ s, j < i) → ∀ q, π i q ≤ π i p → q ≤ p)
    (early : ∀ i, ∀ p : P i, ∃ s : Set (Iio i), s.Countable ∧
      ∀ j : Iio i, (∀ k ∈ s, k < j) → ∀ q,
        ρ j.val i j.property q ≤ ρ j.val i j.property p → q ≤ p)

private theorem cof_two : Order.cof (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType = (Order.succ ℵ₁) :=
  (Ordinal.cof_toType _).trans (isRegular_succ aleph0_lt_aleph_one.le).cof_ord

include ch proj cut comm size last early

private theorem at_two : LongLimit (fun i => (proj i).embed) :=
  of_truncations (isRegular_succ aleph0_lt_aleph_one.le) (Order.lt_succ _) proj cut comm
    (fun i => ((size i).trans_eq ch).trans_lt (Order.lt_succ _)) last early

theorem laver_two (proper : ∀ i, ProperOnClub (P i))
    (next : ∀ i, ∃ τ : Q → RelativeLaver.Stage (P i),
      IsProjection τ ∧ ∀ q, (τ q).base = π i q) :
    BoundingValue PartitionName PartitionName (leStar (B := Completion Q)) (Order.succ ℵ₁) ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion Q)) (Order.succ ℵ₁) ∧
    LongContinuumValue (Completion Q) (Order.succ ℵ₁) := by
  have h := at_two ch proj cut comm size last early
  have step : LaverSteps (fun i => (proj i).embed) := by
    intro i
    obtain ⟨τ,t,m⟩ := next i
    exact ⟨t.embed,RelativeLaver.projection.factor t (proj i) m⟩
  have pair := h.laver step
  have c := h.laver_continuum (cof_two.trans (mk_ord_toType _).symm) proper size ch
    (by rw [mk_ord_toType]; exact isRegular_succ aleph0_lt_aleph_one.le) step
  rw [cof_two] at pair
  rw [mk_ord_toType] at c
  exact ⟨pair.1,pair.2,c⟩

theorem localizer_two (cc : ∀ i, CCC (P i)) {w : ℕ → ℕ} (grow : Localizer.Grows w)
    (next : ∀ i, ∃ τ : Q → RelativeLocalizer.Stage (P i) w,
      IsProjection τ ∧ ∀ q, (τ q).base = π i q) :
    TailPair (Completion Q) (caught w) (Order.succ ℵ₁) (Order.succ ℵ₁) ∧
    BoundingValue PartitionName PartitionName (leStar (B := Completion Q)) (Order.succ ℵ₁) ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion Q)) (Order.succ ℵ₁) ∧
    LongContinuumValue (Completion Q) (Order.succ ℵ₁) := by
  have h := at_two ch proj cut comm size last early
  have step : LocalizerSteps (fun i => (proj i).embed) w := by
    intro i
    obtain ⟨τ,t,m⟩ := next i
    exact ⟨t.embed,(RelativeLocalizer.projection (h := w)).factor t (proj i) m⟩
  have pair := h.localizer grow step
  have c := h.localizer_continuum (cof_two.trans (mk_ord_toType _).symm)
    (fun i => (cc i).properOnClub) size ch
    (by rw [mk_ord_toType]; exact isRegular_succ aleph0_lt_aleph_one.le) grow step
  rw [cof_two] at pair
  rw [mk_ord_toType] at c
  exact ⟨pair.1,pair.2.1,pair.2.2,c⟩

end LongLimit
end InfinitaryCombinatorics.Forcing
