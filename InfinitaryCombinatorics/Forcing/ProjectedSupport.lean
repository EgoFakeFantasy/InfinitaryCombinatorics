import InfinitaryCombinatorics.Forcing.LongSupport
import InfinitaryCombinatorics.Forcing.OrderProjection

/-! Applying the long calculations directly to truncations of preorders.
A support controls extension of conditions once the cut is above it.
No chain condition on the limit or Boolean factor maps are required as input. -/
namespace InfinitaryCombinatorics.Forcing
open Set Cardinal

namespace IsProjection
variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
  {π : Q → P} {τ : R → Q} {σ : R → P}

theorem factor (h : IsProjection π) (t : IsProjection τ) (s : IsProjection σ)
    (eq : ∀ r, π (τ r) = σ r) (a : Completion P) : t.embed (h.embed a) = s.embed a := by
  apply completion_ext
  intro r
  rw [t.cone_embed,h.cone_embed,s.cone_embed,eq]

theorem supported (h : IsProjection π) (p : Q) (cut : ∀ q, π q ≤ π p → q ≤ p) :
    h.embed (cone (π p)) = cone p := by
  refine le_antisymm ?_ (h.cone_embed.mpr le_rfl)
  apply Heyting.Regular.coe_le_coe.mp
  intro q hq
  apply cone_le.mp
  refine cone_le_of_dense fun r l => ?_
  have le := (cone_mono (h.mono l)).trans (h.cone_embed.mp (cone_le.mpr hq))
  have pos : cone (π r) ⊓ cone (π p) ≠ ⊥ := by rw [inf_eq_left.mpr le]; exact cone_pos _
  obtain ⟨b,br,bp⟩ := cone_compat.mp pos
  obtain ⟨u,ur,ub⟩ := h.lift r b br
  exact ⟨u,ur,cone_mono (cut u (ub.trans bp))⟩

end IsProjection

namespace LongLimit

variable {κ : Cardinal.{0}} {Q : Type} [Preorder Q]
  {P : κ.ord.ToType → Type} [∀ i, Preorder (P i)]
  {π : ∀ i, Q → P i} {ρ : ∀ i j, i < j → P j → P i}

theorem of_truncations (reg : κ.IsRegular) (big : ℵ₁ < κ)
    (proj : ∀ i, IsProjection (π i)) (cut : ∀ i j l, IsProjection (ρ i j l))
    (comm : ∀ i j l q, ρ i j l (π j q) = π i q)
    (size : ∀ i, #(P i) < κ)
    (last : ∀ p : Q, ∃ s : Set κ.ord.ToType, s.Countable ∧
      ∀ i, (∀ j ∈ s, j < i) → ∀ q, π i q ≤ π i p → q ≤ p)
    (early : ∀ i, ∀ p : P i, ∃ s : Set (Iio i), s.Countable ∧
      ∀ j : Iio i, (∀ k ∈ s, k < j) → ∀ q,
        ρ j.val i j.property q ≤ ρ j.val i j.property p → q ≤ p) :
    LongLimit (fun i => (proj i).embed) := by
  refine countable_support reg big (fun i => (proj i).injective) ?_ size ?_ ?_
  · intro i j le
    rcases le.eq_or_lt with rfl | l
    · exact Subset.rfl
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(cut i j l).factor (proj j) (proj i) (comm i j l) a⟩
  · intro p
    obtain ⟨s,c,t⟩ := last p
    exact ⟨s,c,fun i hi => ⟨_,(proj i).supported p (t i hi)⟩⟩
  intro i p
  obtain ⟨s,c,t⟩ := early i p
  refine ⟨s,c,fun j hj => ⟨cone (ρ j.val i j.property p),?_⟩⟩
  have f := cut j.val i j.property
  exact (f.factor (proj i) (proj j.val) (comm j.val i j.property) _).symm.trans
    (congrArg (proj i).embed (f.supported p (t j hj)))

end LongLimit
end InfinitaryCombinatorics.Forcing
