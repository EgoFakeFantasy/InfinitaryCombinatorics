import InfinitaryCombinatorics.InnerModel.NativeArithmetic
import InfinitaryCombinatorics.InnerModel.NativeStrict
import InfinitaryCombinatorics.InnerModel.NativeInclusion
import InfinitaryCombinatorics.PCF.SpectrumCharacterization
import InfinitaryCombinatorics.PCF.NormalArithmetic

/-! # Spectra, scales, generators and lower bounds from Dodd–Jensen

These equivalences interpret a single cover sentence in the full graph
universe. The reverse directions use the original representations in
the pseudopower supremum. They do not assume that the product, its
ultrafilter or its scale belongs to the core model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u v
open PCF PcfProject

theorem progressive_spectrum_iff :
    V.{u}.SatisfiesSentence covering ↔ ∀ (I : Type u) (a : I → Cardinal.{u}),
      (∀ i, (a i).IsRegular) → (∀ i, #I < a i) → ∀ τ,
        (Possible a τ ↔ τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ τ = Order.succ μ) :=
  covering_ssh_iff.trans shelahStrong_iff_progressive_spectrum

theorem initial_systems_iff :
    V.{u}.SatisfiesSentence covering ↔ ∀ (I : Type u) (a : I → Cardinal.{u}),
      (∀ i, (a i).IsRegular) → (∀ i, #I < a i) →
        ∀ (X : Type v) (b : X → Cardinal.{u}), (∀ x, (b x).IsRegular) →
          SpectralSystem a b (fun x => {i | a i ≤ b x}) :=
  covering_ssh_iff.trans shelahStrong_iff_initial_systems

theorem all_tails_iff :
    V.{u}.SatisfiesSentence covering ↔
      ∀ (μ : Cardinal.{u}) (X : Type u) (c : X → Cardinal.{u}) (K : PcfProject.Ideal X),
        μ.IsSingular → #X < μ → (∀ x, (c x).IsRegular) →
          (∀ x, c x < μ) → K.IsProper → (∀ ξ < μ, K.Eventually fun x => ξ < c x) →
            HasTrueCofinality (frame c K) (length (Order.succ μ)) :=
  covering_ssh_iff.trans shelahStrong_iff_all_tails

theorem gamma_spectrum_iff :
    V.{u}.SatisfiesSentence strictCovering ↔ ∀ μ θ σ τ : Cardinal.{u},
      μ.IsSingular → θ ≤ μ → ℵ₀ ≤ σ →
        (GammaRepresentable μ θ σ τ ↔
          σ ≤ μ.ord.cof ∧ μ.ord.cof < θ ∧ τ = Order.succ μ) :=
  strictCovering_ssh_iff.trans shelahStrong_iff_full_spectrum

variable {I : Type u} {a : I → Cardinal.{u}} {μ θ σ τ : Cardinal.{u}}

/-- The size on the right counts distinct factors, even for a presentation
with repetitions. The possible cofinalities and the factors live at the
same cardinal universe. -/
theorem spectrum_card (no : ¬ HasInnerMeasurable.{u})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    #{ν // Possible a ν} = #(range a) :=
  (ssh no).spectrum_card hr hp

theorem complete_spectrum (no : ¬ HasInnerMeasurable.{u})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : ℵ₀ ≤ σ) :
    CompletePossible a σ τ ↔ τ ∈ range a ∨
      ∃ μ, FactorLimit a μ ∧ σ ≤ μ.ord.cof ∧ τ = Order.succ μ :=
  (ssh no).complete_possible_iff hr hp hs

/-- The same exact value for all underlying sets, even when the
multiplicity is finite or the base is an aleph fixed point. -/
theorem singular_cov_pp (no : ¬ HasInnerMeasurable.{u}) (hx : #I = μ)
    (hm : μ.IsSingular) (hs : 1 < σ) (lo : σ ≤ μ.ord.cof)
    (hi : μ.ord.cof < θ) (ht : θ ≤ μ) :
    strictCov I μ θ σ = Order.succ μ ∧ ppGammaStrict μ θ σ = Order.succ μ :=
  (strictCovering_ssh_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) strictCovering_derives)).singular_cov_pp
    hx hm hs lo hi ht

theorem power (no : ¬ HasInnerMeasurable.{u}) (hm : ℵ₀ ≤ μ) (ht : μ < θ) :
    θ ^ μ = max (if θ.ord.cof ≤ μ then Order.succ θ else θ) (2 ^ μ) :=
  (inclusion_ssh_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) inclusion_derives)).power hm ht

/-- This lower bound uses only one bad progressive family. The converse
to the PCF conjecture is not used. -/
theorem innerMeasurable_of_pcf_counterexample
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : #{ν // Possible a ν} ≠ #(range a)) : HasInnerMeasurable.{u} :=
  innerMeasurable_of_not_ssh fun h => bad (h.spectrum_card hr hp)

theorem innerMeasurable_of_extra_value
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (poss : Possible a τ) (off : τ ∉ range a)
    (extra : ∀ κ, FactorLimit a κ → τ ≠ Order.succ κ) : HasInnerMeasurable.{u} := by
  apply innerMeasurable_of_not_ssh
  intro h
  obtain ⟨κ, lim, e⟩ := ((h.possible_iff hr hp).mp poss).resolve_left off
  exact extra κ lim e

theorem innerMeasurable_of_no_scale (K : PcfProject.Ideal I)
    (hm : μ.IsSingular) (hi : #I < μ) (hr : ∀ i, (a i).IsRegular)
    (hb : ∀ i, a i < μ) (hk : K.IsProper) (ht : ∀ ξ < μ, K.Eventually fun i => ξ < a i)
    (bad : ¬ HasTrueCofinality (frame a K) (length (Order.succ μ))) :
    HasInnerMeasurable.{u} :=
  innerMeasurable_of_not_ssh fun h => bad (h.tcf_of_tails hm hi hr hb hk ht)

theorem innerMeasurable_of_bad_cover (hx : #I = μ)
    (hm : μ.IsSingular) (hs : 1 < σ) (lo : σ ≤ μ.ord.cof)
    (hi : μ.ord.cof < θ) (ht : θ ≤ μ)
    (bad : strictCov I μ θ σ ≠ Order.succ μ) : HasInnerMeasurable.{u} :=
  innerMeasurable_of_not_ssh fun h => bad (h.singular_cov_pp hx hm hs lo hi ht).1

theorem innerMeasurable_of_bad_power (hm : ℵ₀ ≤ μ) (ht : μ < θ)
    (bad : θ ^ μ ≠ max (if θ.ord.cof ≤ μ then Order.succ θ else θ) (2 ^ μ)) :
    HasInnerMeasurable.{u} :=
  innerMeasurable_of_not_ssh fun h => bad (h.power hm ht)

end InfinitaryCombinatorics.DoddJensen
