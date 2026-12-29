import Formalizations.PullbackSpectrumMAD.Boundaries
import Formalizations.PullbackSpectrumMAD.IndexADS

namespace PullbackSpectrumMAD
open Set Cardinal
open scoped Cardinal

/-- The literal cofinal, order-type-omega ADS version of Theorem C. -/
theorem separatedAt_iff_cofinalADS {μ : Cardinal.{0}}
    (hμ : ℵ₀<μ) (hc : μ<𝔠) (hcf : μ.ord.cof=ℵ₀) :
    (∃ A : Set (Set ℕ), MAD A ∧ ∃ r : SelfReduction A, SeparatedAt r μ) ↔ CofinalIndexADS μ :=
  (separatedAt_iff_indexADS hμ.le hc).trans (cofinalIndexADS_iff_indexADS hμ hcf).symm

theorem allIndexADS_of_cofinal
    (h : ∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → CofinalIndexADS μ) : AllIndexADS :=
  fun μ hμ hc hcf => (cofinalIndexADS_iff_indexADS hμ hcf).mp (h μ hμ hc hcf)

/-- Jensen--Steel and Matet may be supplied as the standard cofinal ADS
receiver, giving the full actual spectrum including all separated jumps. -/
theorem cofinal_ADS_receiver
    (h : ∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → CofinalIndexADS μ) :
    ∃ W : SpectrumWitness ℕ,
      (∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → SeparatedAt W.r μ) ∧
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      Set.image fixedANat '' W.A = W.A :=
  spectrum_separated_of_allADS (allIndexADS_of_cofinal h)

/-- Actual equality of the image family under the fixed permutation,
not just one-sided forward inclusion. -/
theorem fixed_maps_spectrum_onto (h : AllIndexS) :
    ∃ W : SpectrumWitness ℕ,
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      (Set.image fixedANat '' W.A = W.A) := by
  obtain ⟨W,hf,ha⟩ := fixed_spectrum_nat_of_allIndexS h
  refine ⟨W,hf,?_⟩
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (ha b hb).1
  · intro h
    refine ⟨fixedANat.symm '' a,(ha a h).2,?_⟩
    rw [image_image]
    have he : (fun x => fixedANat (fixedANat.symm x))=id := funext fixedANat.apply_symm_apply
    rw [he,image_id]

/-- The point injection b of Theorem E preserves the actual generated ideal. -/
theorem fixed_b_KB (h : AllIndexS) :
    ∃ W : SpectrumWitness ℕ,
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      (Set.image fixedANat '' W.A = W.A) ∧
      ∀ s, InIdeal W.A s → InIdeal W.A (fixedBNat ⁻¹' s) := by
  obtain ⟨W,hf,ha⟩ := fixed_maps_spectrum_onto h
  refine ⟨W,hf,ha,?_⟩
  intro s hs
  have e : W.r.f 0 = fixedBNat := by rw [hf]; simp
  have h' := W.r.ideal_preserving 0 hs
  rwa [e] at h'

end PullbackSpectrumMAD
