import InfinitaryCombinatorics.PCF.ProductBoxes
import InfinitaryCombinatorics.PCF.StrictCoverSpectrum

/-!
# Positive boxes at a singular strong limit

Abraham–Magidor, Cardinal Arithmetic, Corollary 8.19. Cutting both
blocks and targets at cofinality-many places also yields exact unions.
The proof makes no assumption on θ^|I| or 2^θ.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {J : Ideal I} {κ θ σ M : Cardinal.{u}}

theorem ExactBound.cover (h : ExactBound X κ σ M) : CoverBound X κ κ σ M := by
  obtain ⟨P,hP,hb,hc⟩ := h
  refine ⟨P,hP,hb,fun S hS => ?_⟩
  obtain ⟨F,hF,hs,he⟩ := hc S hS
  exact ⟨F,hF,hs,he.ge⟩

/-- When cf θ < σ, a target of size θ costs fewer than σ targets
of size strictly below θ. The block cutoff does not change. -/
theorem StrictCoverBound.include_limit (h : StrictCoverBound X κ θ σ M)
    (ht : ℵ₀ ≤ θ) (hs : σ.IsRegular) (hc : θ.ord.cof < σ) :
    StrictCoverBound X κ (Order.succ θ) σ M := by
  obtain ⟨P,hP,hb,hcov⟩ := h
  refine ⟨P,hP,hb,fun S hS => ?_⟩
  obtain ⟨e⟩ := (Cardinal.le_def S (Point θ)).mp
    ((Order.lt_succ_iff.mp hS).trans_eq (mk_ord_toType θ).symm)
  obtain ⟨Q,_,hq,ht'⟩ := (strictCoverBound_initial (θ := Order.succ θ) ht
    (one_lt_aleph0.trans_le hs.aleph0_le) le_rfl (Or.inl hc)).of_embedding e
  obtain ⟨U,hU,hu,h⟩ := ht' univ (mk_univ.trans_lt hS)
  choose F hF hf he using fun D : U => hcov (Subtype.val '' D.val)
    (mk_image_le.trans_lt (hq _ (hU D.property)))
  refine ⟨⋃ D, F D,iUnion_subset hF,
    (card_iUnion_lt_iff_forall_of_isRegular hs hu).mpr hf,fun x hx => ?_⟩
  obtain ⟨D,hD,hx'⟩ := mem_sUnion.mp (h (mem_univ (⟨x,hx⟩ : S)))
  exact sUnion_mono (subset_iUnion F (⟨D,hD⟩ : U))
    (he ⟨D,hD⟩ (mem_image_of_mem _ hx'))

/-- Shrink the block cutoff when the cofinality is small. -/
theorem StrictCoverBound.shrink_limit (h : StrictCoverBound X (Order.succ θ) κ σ M)
    (ht : ℵ₀ ≤ θ) (hs : σ.IsRegular) (hc : θ.ord.cof < σ) (hl : θ ≤ M) :
    StrictCoverBound X θ κ σ M :=
  h.refine (strictCoverBound_initial ht (one_lt_aleph0.trans_le hs.aleph0_le)
    hl (Or.inl hc)) hs (ht.trans hl)

/-- Individual powers below θ, not the full 2^θ, pay for exact unions. -/
theorem StrictCoverBound.to_exact (h : StrictCoverBound X θ (Order.succ κ) σ M)
    (ht : θ.IsStrongLimit) (hl : θ ≤ M) : ExactBound X κ σ M := by
  obtain ⟨P,hP,hb,hc⟩ := h
  exact exactBound_of_power (ht.aleph0_le.trans hl) hP (fun C hC =>
    (ht.isStrongPrelimit (hb C hC)).le.trans hl) (fun S hS =>
      hc S (Order.lt_succ_iff.mpr hS))

/-- Refine every local cover at the singular value θ to all smaller
targets. Most importantly, this costs only the original number of blocks. -/
theorem CoverBound.exact_below (h : CoverBound X θ θ σ M)
    (ht : θ.IsStrongLimit) (hs : σ.IsRegular) (hc : θ.ord.cof < σ)
    (hl : θ ≤ M) (hk : κ ≤ θ) : ExactBound X κ σ M := by
  obtain ⟨P,hP,hb,hs'⟩ := (strictCoverBound_succ_iff.mpr h).shrink_limit
    ht.aleph0_le hs hc hl
  exact StrictCoverBound.to_exact (κ := κ) (σ := σ) ⟨P,hP,hb,fun S hS =>
    hs' S (Order.lt_succ_iff.mpr ((Order.lt_succ_iff.mp hS).trans hk))⟩ ht hl

/-- Corollary 8.19, in the stronger exact-union formulation. In
particular all factors may lie above θ, as in the original fixed-size
notation. Small factors of size at most σ are allowed as well. -/
theorem singular_product_boxes {A : I → Type u} (hj : J.IsProper)
    (hs : σ.IsRegular) (hi : #I < σ) (hst : σ < θ)
    (hpow : ∀ r < σ, r ^ #I < σ)
    (ht : θ.IsStrongLimit) (hc : θ.ord.cof < σ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (ha : ∀ i, #(A i) ≤ σ ∨ θ ≤ #(A i))
    (hcov : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    ExactBound X θ σ #X := by
  have small (ρ) (hρ : ρ < θ) : CoverBound X θ ρ σ #X := by
    let r := max ρ σ
    have hr : r < θ := max_lt hρ hst
    have localBound (i) : CoverBound (A i) r r σ #(A i) := by
      rcases ha i with h|h
      · obtain ⟨P,hP,_,ht'⟩ := hcov i
        exact ⟨P,hP,fun C _ => (mk_set_le C).trans (h.trans (le_max_right _ _)),
          fun S hS => ht' S (hS.trans hr.le)⟩
      exact ((hcov i).exact_below ht hs hc h hr.le).cover
    obtain ⟨P,hP,hb,ht'⟩ := product_boxes hj hs hi (le_max_right ρ σ) hpow
      (hr.trans hl) he localBound
    exact ⟨P,hP,fun C hC => (hb C hC).trans (power_lt_limit ht hr (hi.trans hst)).le,
      fun S hS => ht' S (hS.trans (le_max_left _ _))⟩
  have h := strictCoverBound_of_smaller (ht.aleph0_le.trans hl.le) hl.le small
  exact ((h.shrink_limit ht.aleph0_le hs hc hl.le).include_limit
    ht.aleph0_le hs hc).to_exact ht hl.le

/-- The numerical form. If a factor is below θ, equality of its
covering number with its size already forces it to have size ≤ 1. -/
theorem covSize_of_singular_disagreement {A : I → Type u} (hj : J.IsProper)
    (hs : σ.IsRegular) (hi : #I < σ) (hst : σ < θ)
    (hpow : ∀ r < σ, r ^ #I < σ)
    (ht : θ.IsStrongLimit) (hc : θ.ord.cof < σ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (hcov : ∀ i, covSize (A i) θ θ σ = #(A i)) :
    covSize X θ θ σ = #X ∧ ExactBound X θ σ #X := by
  have h1 := one_lt_aleph0.trans_le hs.aleph0_le
  have spec (i) := covSize_spec (X := A i) (κ := θ) le_rfl h1
  have ha (i) : #(A i) ≤ σ ∨ θ ≤ #(A i) := by
    rcases le_total θ #(A i) with h|h
    · exact Or.inr h
    have bound : CoverBound (A i) θ θ σ 1 := by
      refine ⟨{Set.univ},by simp,?_,fun S _ =>
        ⟨{Set.univ},Subset.rfl,by simpa using h1,by simp⟩⟩
      rintro C hC
      exact (mk_set_le C).trans h
    exact Or.inl ((hcov i).symm.trans_le (((spec i).2 bound).trans h1.le))
  have H := singular_product_boxes hj hs hi hst hpow ht hc hl he ha
    (fun i => CoverBound.enlarge (spec i).1 (hcov i).le)
  have h := covSize_spec (X := X) (κ := θ) le_rfl h1
  exact ⟨le_antisymm (h.2 H.cover) (CoverBound.base h.1 ht.aleph0_le hl
    (one_lt_aleph0.le.trans ht.aleph0_le)),H⟩

end InfinitaryCombinatorics.PCF
