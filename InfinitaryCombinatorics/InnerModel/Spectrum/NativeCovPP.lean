import InfinitaryCombinatorics.InnerModel.Spectrum.CovPP
import InfinitaryCombinatorics.InnerModel.Spectrum.NativeGamma

/-! # The exact minimum and the attained maximum -/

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
variable {μ θ σ : Cardinal.{u}}

theorem equalityValues (h : V.{u}.SatisfiesSentence covPP)
    (hm : μ.IsSingular) (hs : 1 < σ) (le : σ ≤ μ.ord.cof) (lo : μ.ord.cof < θ) (ht : θ ≤ μ) :
    strictCov (Point μ) μ θ σ = Order.succ μ ∧
      {τ | GammaRepresentable μ θ σ τ} = {Order.succ μ} := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
    (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hm.aleph0_le)
  have test := (equality_iff_models zf).mp h _ _ _ _ _ _ ordinals.omega (ordinals.cardinal μ)
    ((cofinality_iff lim).mpr rfl) (ordinals.into (ord_lt_ord.mpr hm.cof_ord_lt))
    (ordinals.cardinal θ) (ordinals.into (ord_lt_ord.mpr lo))
    (ordinals.le.mpr (ord_le_ord.mpr ht)) (ordinals.cardinal σ) (oneBelow_iff.mpr hs)
    (ordinals.le.mpr (ord_le_ord.mpr le)) (hartogs μ)
  refine ⟨(strictValue_iff ht hs).mp test.1, ?_⟩
  ext τ
  exact (gamma_read hm).symm.trans ((test.2 (ordinals.val τ.ord)).trans
    ⟨fun eq => ord_injective (ordinals.injective eq), fun eq => by
      change τ = Order.succ μ at eq
      rw [eq]⟩)

theorem covPP_native_iff : V.{u}.SatisfiesSentence covPP ↔ ShelahStrong.{u} := by
  constructor
  · intro h
    exact strictCovering_ssh_iff.mp (strictCovering_native_iff.mpr fun _ _ _ hm hs le lo ht =>
      (equalityValues h hm hs le lo ht).1)
  intro ssh
  have hc := (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc equality_derives)
    (strictCovering_ssh_iff.mpr ssh)
  exact (implication_iff _ _).mp hc (gamma_native_iff.mpr ssh)

theorem covPP_from_derivation (no : ¬ HasInnerMeasurable.{u}) (hm : μ.IsSingular)
    (hs : 1 < σ) (le : σ ≤ μ.ord.cof) (lo : μ.ord.cof < θ) (ht : θ ≤ μ) :
    strictCov (Point μ) μ θ σ = ppGammaStrict μ θ σ ∧
      ppGammaStrict μ θ σ = Order.succ μ ∧ GammaRepresentable μ θ σ (Order.succ μ) := by
  obtain ⟨val, spec⟩ := equalityValues
    (FirstOrderSemantics.sound_l (nativeModels no) covPP_derives) hm hs le lo ht
  have e : ppGammaStrict μ θ σ = Order.succ μ := by rw [ppGammaStrict, spec, csSup_singleton]
  exact ⟨val.trans e.symm, e, show Order.succ μ ∈ {τ | GammaRepresentable μ θ σ τ} by
    rw [spec]
    exact mem_singleton _⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
