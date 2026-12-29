import InfinitaryCombinatorics.MAD.FrechetFSigma
import InfinitaryCombinatorics.MAD.RowPowerDiagonal

/-!
# Exact descriptive complexity for Fréchet exhaustion ideals

The non-Fσ alternative in the row classification is a copy of the
row power of Fin. Transport its universal test along the given
bijection, without changing the coding of the ideal.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal
open scoped ENNReal

theorem eq_rowPower_of_pushforward {J K : SetIdeal ℕ} (e : ℕ ≃ ℕ × ℕ)
    (eq : J.pushforward e = product (emptyOnly ℕ) K) : J = rowPower e K := by
  unfold rowPower
  rw [← eq]
  apply PcfProject.Ideal.ext
  intro s
  change J.Small s ↔ J.Small (fun i => s (e.symm (e i)))
  simp only [Equiv.symm_apply_apply]

private theorem finiteSet_fsigma : FSigma (finiteSet ℕ) := by
  have h := finiteSet_localize_fsigma univ
  change FSigma ((finiteSet ℕ).localize (fun _ => True)) at h
  rwa [localize_true] at h

namespace IsSubmeasure
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)
  (hl : LowerSC φ) (hf : Frechet h.exh)

include hl hf

/-- A Gδσ presentation already suffices to fall into the Fσ case. -/
theorem frechet_exh_fsigma_iff_gdelta_sigma :
    FSigma h.exh ↔ ∃ H : ℕ → ℕ → Set (ℕ → Bool), (∀ i n, IsOpen (H i n)) ∧
      codes h.exh = ⋃ i, ⋂ n, H i n := by
  constructor
  · rintro ⟨F,hF,eq⟩
    choose H ho he using fun i => (hF i).isGδ.eq_iInter_nat
    exact ⟨H,ho,eq.trans (congrArg (fun A => ⋃ i, A i) (funext he))⟩
  intro low
  by_contra high
  obtain ⟨e,eq⟩ := (h.frechet_exh_not_fsigma_iff_equiv_product hl hf).mp high
  rw [eq_rowPower_of_pushforward e eq] at low
  exact rowPower_not_gdelta_sigma e finiteSet_fsigma
    ⟨finiteSet_isProper,fun _ => finite_singleton _⟩ low

/-- Together with `exh_fsigma_delta`, this gives Fσδ-completeness on
Cantor space for every ideal in the other case. -/
theorem frechet_exh_continuous_reduction (high : ¬ FSigma h.exh)
    (F : ℕ → ℕ → Set (ℕ → Bool)) (hc : ∀ i n, IsClosed (F i n)) :
    ∃ g : (ℕ → Bool) → ℕ → Bool, Continuous g ∧
      ∀ x, g x ∈ codes h.exh ↔ x ∈ ⋂ i, ⋃ n, F i n := by
  obtain ⟨e,eq⟩ := (h.frechet_exh_not_fsigma_iff_equiv_product hl hf).mp high
  rw [eq_rowPower_of_pushforward e eq]
  exact rowPower_continuous_reduction e finiteSet_fsigma
    ⟨finiteSet_isProper,fun _ => finite_singleton _⟩ F hc

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
