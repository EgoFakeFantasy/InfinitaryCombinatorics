import InfinitaryCombinatorics.InnerModel.Spectrum.ReadGamma
import InfinitaryCombinatorics.InnerModel.Products.Native
import InfinitaryCombinatorics.InnerModel.NativeStrict

/-! # Strict representations and their attained supremum -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products
variable {μ θ σ τ : Cardinal.{u}}

theorem gammaValues (h : V.{u}.SatisfiesSentence gammaSpectrum)
    (hm : μ.IsSingular) (ht : θ ≤ μ) :
    GammaRepresentable μ θ σ τ ↔
      σ ≤ μ.ord.cof ∧ μ.ord.cof < θ ∧ τ = Order.succ μ := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
    (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hm.aleph0_le)
  rw [← gamma_read hm, (gamma_iff_models zf).mp h _ _ _ _ _ _ _ ordinals.omega
    (ordinals.cardinal μ) ((cofinality_iff lim).mpr rfl)
    (ordinals.into (ord_lt_ord.mpr hm.cof_ord_lt)) (hartogs μ)
    (ordinals.cardinal θ) (ordinals.le.mpr (ord_le_ord.mpr ht)) (ordinals.cardinal σ)]
  exact and_congr (ordinals.le.trans ord_le_ord)
    (and_congr (ordinals.lt.trans ord_lt_ord)
      ⟨fun eq => ord_injective (ordinals.injective eq), fun eq => by rw [eq]⟩)

theorem gamma_native_iff : V.{u}.SatisfiesSentence gammaSpectrum ↔ ShelahStrong.{u} := by
  constructor
  · exact fun h => shelahStrong_iff_full_spectrum.mpr fun _ _ _ _ hm ht _ => gammaValues h hm ht
  intro ssh
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc tails_gamma_derives)
    (tails_native_iff.mpr ssh)

theorem attainedGamma (h : V.{u}.SatisfiesSentence gammaSpectrum)
    (hm : μ.IsSingular) (hs : σ ≤ μ.ord.cof) (lo : μ.ord.cof < θ) (ht : θ ≤ μ) :
    ppGammaStrict μ θ σ = Order.succ μ ∧ GammaRepresentable μ θ σ (Order.succ μ) := by
  have eq : {ν | GammaRepresentable μ θ σ ν} = {Order.succ μ} := by
    ext ν
    exact (gammaValues h hm ht).trans
      ((and_iff_right hs).trans (and_iff_right lo))
  refine ⟨?_, (gammaValues h hm ht).mpr ⟨hs, lo, rfl⟩⟩
  rw [ppGammaStrict, eq, csSup_singleton]

end InfinitaryCombinatorics.DoddJensen.Spectrum
