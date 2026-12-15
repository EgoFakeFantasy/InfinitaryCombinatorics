import InfinitaryCombinatorics.PCF.CCCLinked
import InfinitaryCombinatorics.PCF.PpWidthStability

/-!
# Regularizing the completeness parameter

The threshold on the size of an index family is strict. At a singular
cardinal σ, closing an ideal under all unions of size <σ already closes
it under σ unions. This is a fact about the very same ideal; it does not
use extension to a more complete ideal. Finite cutoffs are automatic.

We apply the normalization to both PCF representation conventions and
to the width comparison in Shelah, Sh:E12, Note 6.12. No regularity of
the input completeness parameter is needed for this comparison.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {μ σ ρ θ τ κ : Cardinal.{u}} {α : Ordinal.{u}}

/-- A σ-indexed union can be regrouped into cf σ many shorter unions.
This works for all ideals, including improper ones. -/
theorem complete_succ_of_singular (hs : σ.IsSingular) {J : Ideal I}
    (hc : SetIdeal.CompleteBelow J σ) : SetIdeal.CompleteBelow J (Order.succ σ) := by
  intro X hX f hf
  rcases (Order.lt_succ_iff.mp hX).lt_or_eq with h|h
  · exact hc h f hf
  obtain ⟨S,hS,hcov⟩ := small_cover_cof
    (show #(univ : Set X) = σ from mk_univ.trans h) hs.aleph0_le
  let g x := ⋃ y : S x, f y.val
  have hg (x) : J.Small (· ∈ (g x)) := hc (hS x) _ (fun y => hf y.val)
  apply J.subset_small (hc ((mk_ord_toType _).trans_lt hs.cof_ord_lt) g hg)
  intro i hi
  obtain ⟨y,hy⟩ := mem_iUnion.mp hi
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hcov (mem_univ y))
  exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨⟨y,hx⟩,hy⟩⟩

/-- The least infinite regular bound at or above σ. -/
noncomputable def completenessCut (σ : Cardinal.{u}) : Cardinal.{u} := by
  classical
  exact if σ < ℵ₀ then ℵ₀ else if σ.IsRegular then σ else Order.succ σ

theorem completenessCut_spec (σ : Cardinal.{u}) :
    (completenessCut σ).IsRegular ∧ σ ≤ completenessCut σ ∧
      ∀ ρ : Cardinal.{u}, ρ.IsRegular → σ ≤ ρ → completenessCut σ ≤ ρ := by
  unfold completenessCut
  split
  next h => exact ⟨isRegular_aleph0,h.le,fun _ hr _ => hr.aleph0_le⟩
  next h =>
    split
    next h' => exact ⟨h',le_rfl,fun _ _ hle => hle⟩
    next h' =>
      refine ⟨isRegular_succ (le_of_not_gt h),Order.le_succ _,fun ρ hr hle => ?_⟩
      exact Order.succ_le_iff.mpr (lt_of_le_of_ne hle (fun he => h' (he.symm ▸ hr)))

theorem complete_cut_iff (J : Ideal I) (σ : Cardinal.{u}) :
    SetIdeal.CompleteBelow J (completenessCut σ) ↔ SetIdeal.CompleteBelow J σ := by
  constructor
  · intro h X hX
    exact h (hX.trans_le (completenessCut_spec σ).2.1)
  intro h
  unfold completenessCut
  split
  next => exact complete_aleph0 J
  next hσ =>
    split
    next => exact h
    next hn =>
      exact complete_succ_of_singular ((isRegular_or_isSingular (le_of_not_gt hσ)).resolve_left hn) h

/-- Normalization leaves the original data unchanged, including
the greatest-possible-cofinality field. -/
theorem gammaRepresentable_cut_iff :
    GammaRepresentable μ θ (completenessCut σ) τ ↔ GammaRepresentable μ θ σ τ := by
  simp only [GammaRepresentable,complete_cut_iff]

theorem gammaRep_cut_iff :
    GammaRep μ θ (completenessCut σ) τ ↔ GammaRep μ θ σ τ := by
  simp only [GammaRep,complete_cut_iff]

theorem ppGammaStrict_cut :
    ppGammaStrict μ θ (completenessCut σ) = ppGammaStrict μ θ σ := by
  simp only [ppGammaStrict,gammaRepresentable_cut_iff]

/-- The same-completeness short-jump theorem for any σ, including
singular and finite cutoffs. -/
theorem gamma_iff_of_short_jump_any (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (ht : θ < μ) (hw : θ < κ)
    (hj : ppGammaStrict μ (Order.succ θ) σ < ℵ_ (α + (Order.succ θ).ord)) :
    GammaRepresentable μ κ σ τ ↔ GammaRepresentable μ (Order.succ θ) σ τ := by
  obtain ⟨hr,_,hle⟩ := completenessCut_spec σ
  have hs := hle _ (isRegular_cof (isSuccLimit_ord hm.aleph0_le)) hσ
  exact gammaRepresentable_cut_iff.symm.trans
    ((gamma_iff_of_short_jump hm ha hr hs hθ ht hw (ppGammaStrict_cut.trans_lt hj)).trans
      gammaRepresentable_cut_iff)

end InfinitaryCombinatorics.PCF
