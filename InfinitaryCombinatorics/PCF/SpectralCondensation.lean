import InfinitaryCombinatorics.PCF.SpectralResidualWidth
import InfinitaryCombinatorics.PCF.SigmaComplete

/-!
# Condensation below the actual maximum

A large spectrum at a single top label is not by itself an obstruction.
With separated ranks and small lower prefixes, a failure forces many
proper condensation labels, or one proper label at which the width
is already strictly larger than the cut on every generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ν τ : Cardinal.{u}}

/-- A proper upper rank whose every generator has at least μ upper labels. -/
def spectralCondensations (a : I → Cardinal.{u}) (μ : Cardinal.{u}) :
    Set Cardinal.{u} :=
  {ν | Possible a ν ∧ μ < ν ∧ (∃ τ, Possible a τ ∧ ν < τ) ∧
    ∀ S, Generates a ν S → lift.{u+1} μ ≤ #(upperTrace a μ S)}

/-- The outer label can be forced to absorb μ fresh labels even
after fixing an arbitrary list of at most μ exceptions. The choice
of the generator at this label is still completely free. -/
theorem spectral_residual_obstruction
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (bad : ¬ HasSpectralSystem a) (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ) :
    ∃ ν ∈ spectralCondensations a μ, ∀ S, Generates a ν S →
      lift.{u+1} μ ≤ #↥(upperTrace a μ S \ P : Set _) := by
  have h := mt (spectral_of_residual_tests hr hp sep hpre old P pay) bad
  push Not at h
  obtain ⟨ν,hn,high,top,many⟩ := h
  exact ⟨ν,⟨hn,high,top,fun S hs => (many S hs).trans
    (mk_le_mk_of_subset diff_subset)⟩,many⟩

/-- The obstruction is below, not merely at, the maximum of the
spectrum. No cofinality restriction on the cut is used. -/
theorem spectral_condensation
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hi : ℵ₀ ≤ μ) (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (lists : ∀ χ < μ, FactorLimit a χ → ∃ l : Point χ → Cardinal.{u},
      ∀ ν, FirstTrace a χ ν → ν ∈ range l)
    (bad : ¬ HasSpectralSystem a) :
    lift.{u+1} μ < #(spectralCondensations a μ) ∨
      ∃ ν ∈ spectralCondensations a μ, ∀ S, Generates a ν S →
        lift.{u+1} μ < #(upperTrace a μ S) := by
  classical
  by_contra! h
  let D := spectralCondensations a μ
  choose S gen small using fun x : D => h.2 x.val x.property
  let P := ⋃ x, upperTrace a μ (S x)
  have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hi
  have hp' : #P ≤ lift.{u+1} μ := union_size hω h.1 small
  obtain ⟨ν,hn,many⟩ := spectral_residual_obstruction hr hp sep hpre
    (low_cohort_book hr hp lists) bad P hp'
  let x : D := ⟨ν,hn⟩
  have false_bound := many (S x) (gen x)
  have sub : upperTrace a μ (S x) ⊆ P := subset_iUnion (fun y => upperTrace a μ (S y)) x
  rw [diff_eq_empty.mpr sub] at false_bound
  exact (aleph0_pos.trans_le hω).not_ge
    (false_bound.trans_eq (mk_eq_zero_iff.mpr (by infer_instance)))

end InfinitaryCombinatorics.PCF
