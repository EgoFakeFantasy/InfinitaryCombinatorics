import InfinitaryCombinatorics.Forcing.SacksCodes
import InfinitaryCombinatorics.Forcing.SacksCover

/-! The countable cover argument handles ℵ₁ unconditionally.
A small dense basis handles larger cardinals under CH. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {X I : Type}

theorem DenseBasis.chain_of_size {D : Set B} (d : DenseBasis D) {κ : Cardinal}
    (small : #D < κ) : ChainCondition κ B := by
  intro A pos anti
  choose f hf using fun a : A => show ∃ b : D, b.val ≤ a.val from by
    obtain ⟨b,hb,l⟩ := d.2 a.val (pos _ a.property)
    exact ⟨⟨b,hb⟩,l⟩
  have inj : Function.Injective f := by
    intro a b e
    by_contra ne
    have l : (f a).val ≤ b.val := by rw [e]; exact hf b
    exact d.1 _ (f a).property (bot_unique ((le_inf (hf a) l).trans_eq
      (anti a.property b.property (fun h => ne (Subtype.ext h)))))
  exact (mk_le_of_injective inj).trans_lt small

/-- Reindexing includes the empty family. No choice of a member
of the alphabet is needed. -/
theorem countable_test [Nonempty X] (small : #I ≤ ℵ₀)
    {v : I → X → B} (hv : PartitionName v) (test : X → (X → B) → B)
    (h : ∀ w : ℕ → X → B, PartitionName w → (⨅ x, ⨆ i, test x (w i)) = ⊥) :
    (⨅ x, ⨆ i, test x (v i)) = ⊥ := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact bot_unique ((iInf_le _ x).trans (iSup_le fun i => (empty.false i).elim))
  | inr ne =>
    haveI : Countable I := mk_le_aleph0_iff.mp small
    obtain ⟨f,onto⟩ := exists_surjective_nat I
    have l := h (v ∘ f) ⟨fun i => hv.1 (f i),fun i => hv.2 (f i)⟩
    refine bot_unique (le_trans ?_ l.le)
    refine le_iInf fun x => (iInf_le _ x).trans (iSup_le fun i => ?_)
    obtain ⟨j,rfl⟩ := onto i
    exact le_iSup (fun n => test x (v (f n))) j

namespace Sacks

theorem chain : ChainCondition (Order.succ 𝔠) Algebra :=
  cone_dense.chain_of_size (Order.lt_succ_of_le (mk_range_le.trans size))

theorem preserves_cardinals {v : I → X → Algebra} (hv : PartitionName v)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (big : ℵ₀ < #X) (lt : #I < #X) :
    (⨅ x, ⨆ i, v i x) = ⊥ := by
  rcases le_or_gt #I ℵ₀ with s|s
  · haveI : Nonempty X := mk_ne_zero_iff.mp (aleph0_pos.trans big).ne'
    exact countable_test s hv (fun x w => w x) (fun _ hw => no_collapse hw big)
  exact chain.noCollapse (isRegular_succ aleph0_le_continuum)
    (Order.succ_le_of_lt (ch.trans_lt ((aleph_one_le_iff.mpr s).trans_lt lt))) lt hv

theorem preserves_cofinalities [Preorder X] {v : I → X → Algebra} (hv : PartitionName v)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (big : ℵ₀ < Order.cof X) (lt : #I < Order.cof X) :
    (⨅ x, ⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ := by
  rcases le_or_gt #I ℵ₀ with s|s
  · haveI : Nonempty X := mk_ne_zero_iff.mp ((aleph0_pos.trans big).trans_le
      ((Order.cof_le (show IsCofinal (univ : Set X) from fun x => ⟨x,mem_univ _,le_rfl⟩)).trans_eq
        mk_univ)).ne'
    exact countable_test s hv (fun x w => event w (x ≤ ·))
      (fun _ hw => no_countable_cofinal hw big)
  obtain ⟨x,hx⟩ := chain.notCofinal (isRegular_succ aleph0_le_continuum)
    (Order.succ_le_of_lt (ch.trans_lt ((aleph_one_le_iff.mpr s).trans_lt lt))) lt hv
  exact bot_unique ((iInf_le _ x).trans_eq hx)

end Sacks

end InfinitaryCombinatorics.Forcing
