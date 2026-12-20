import InfinitaryCombinatorics.InnerModel.ReadStrictFamilies
import InfinitaryCombinatorics.InnerModel.NativeCover
import InfinitaryCombinatorics.InnerModel.SmallCofinality
import InfinitaryCombinatorics.PCF.SingularBlockCover

/-! # The strict covering sentence and the native PCF window -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF

theorem strictCovering_native_iff :
    V.{u}.SatisfiesSentence strictCovering ↔
      ∀ κ θ σ : Cardinal.{u}, κ.IsSingular → 1 < σ → σ ≤ κ.ord.cof →
        κ.ord.cof < θ → θ ≤ κ → strictCov (Point κ) κ θ σ = Order.succ κ := by
  rw [strictCovering_iff zf]
  constructor
  · intro h κ θ σ hk hs sd dt tk
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hk.aleph0_le)
    exact (strictValue_iff tk hs).mp (h _ _ _ _ _ _ ordinals.omega (ordinals.cardinal κ)
      ((cofinality_iff lim).mpr rfl) (ordinals.into (ord_lt_ord.mpr hk.cof_ord_lt))
      (ordinals.cardinal θ) (ordinals.into (ord_lt_ord.mpr dt))
      (ordinals.le.mpr (ord_le_ord.mpr tk)) (ordinals.cardinal σ) (oneBelow_iff.mpr hs)
      (ordinals.le.mpr (ord_le_ord.mpr sd)) (hartogs κ))
  intro h w k d t s n _ ck cf dk ct dt tk cs one sd next
  obtain ⟨κ, rfl⟩ := initial ck
  obtain ⟨θ, rfl⟩ := initial ct
  obtain ⟨σ, rfl⟩ := initial cs
  obtain rfl := cofinality_read cf
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  have inf := omega0_le_ord.mp (ordinals.le.mp
    (ordinals.omega.subset_limitOrdinal (ZF.modelsKP zf) seq.isLimitOrdinal))
  have hk : κ.IsSingular := ⟨inf, (ord_lt_ord.mp (ordinals.lt.mp dk)).ne⟩
  have ht := ord_le_ord.mp (ordinals.le.mp tk)
  have hs := oneBelow_iff.mp one
  rw [unique_hartogs next (hartogs κ)]
  exact (strictValue_iff ht hs).mpr (h κ θ σ hk hs
    (ord_le_ord.mp (ordinals.le.mp sd)) (ord_lt_ord.mp (ordinals.lt.mp dt)) ht)

theorem strictCovering_ssh_iff :
    V.{u}.SatisfiesSentence strictCovering ↔ ShelahStrong.{u} := by
  rw [strictCovering_native_iff]
  constructor
  · intro h
    apply shelahStrong_iff_strict_single.mpr
    intro κ hk
    have lo : (2 : Cardinal.{u}) ≤ ℵ₀ := by simp
    exact h κ _ _ hk one_lt_two
      (lo.trans (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le)
      (Order.lt_succ _) (Order.succ_le_iff.mpr hk.cof_ord_lt)
  intro h κ θ σ hk hs sd dt tk
  exact (h.singular_cov_pp (mk_ord_toType κ) hk hs sd dt tk).1

/-- The endpoint in the original single-block calculation consumes the
derivation of the exact value, including its internal lower bound. -/
theorem full_single_cover (no : ¬ HasInnerMeasurable.{u}) {κ : Cardinal.{u}}
    (hk : κ.IsSingular) : strictCov (Point κ) κ κ 2 = Order.succ κ := by
  have h := strictCovering_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) strictCovering_derives)
  exact h κ κ 2 hk one_lt_two ((show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans
    (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le) hk.cof_ord_lt le_rfl

end InfinitaryCombinatorics.DoddJensen
