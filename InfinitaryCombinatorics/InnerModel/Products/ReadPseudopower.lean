import InfinitaryCombinatorics.InnerModel.Products.ReadRepresentation

/-! # Both directions between the pseudopower sentence and native SSH -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject

theorem exactLengths (h : V.{u}.SatisfiesSentence pseudopowers)
    {μ ρ τ : Cardinal.{u}} (hm : μ.IsSingular) (hr : ρ < μ) :
    Represented μ ρ τ ↔ μ.ord.cof ≤ ρ ∧ τ = Order.succ μ := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
    (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hm.aleph0_le)
  rw [← represented_iff, (pp_iff_models zf).mp h _ _ _ _ _ _ ordinals.omega
    (ordinals.cardinal μ) ((cofinality_iff lim).mpr rfl)
    (ordinals.into (ord_lt_ord.mpr hm.cof_ord_lt)) (hartogs μ)
    (ordinals.cardinal ρ) (ordinals.into (ord_lt_ord.mpr hr))]
  exact and_congr (ordinals.le.trans ord_le_ord)
    ⟨fun eq => ord_injective (ordinals.injective eq), fun eq => by rw [eq]⟩

theorem pp_native_iff : V.{u}.SatisfiesSentence pseudopowers ↔ ShelahStrong.{u} := by
  constructor
  · intro h μ hm
    have eq : {τ | Represented μ μ.ord.cof τ} = {Order.succ μ} := by
      ext τ
      exact (exactLengths h hm hm.cof_ord_lt).trans (and_iff_right le_rfl)
    unfold pseudopower ppAt
    rw [eq, csSup_singleton]
  intro ssh
  apply (pp_iff_models zf).mpr
  intro w m d t r u hw cm cf dm next cr rm
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨μ, rfl⟩ := initial cm
  obtain ⟨ρ, rfl⟩ := initial cr
  obtain rfl := cofinality_read cf
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  have inf := omega0_le_ord.mp (ordinals.le.mp
    (ordinals.omega.subset_limitOrdinal (ZF.modelsKP zf) seq.isLimitOrdinal))
  have hm : μ.IsSingular := ⟨inf, (ord_lt_ord.mp (ordinals.lt.mp dm)).ne⟩
  have hr := ord_lt_ord.mp (ordinals.lt.mp rm)
  rw [unique_hartogs next (hartogs μ)]
  constructor
  · intro rep
    obtain ⟨τ, rfl⟩ := initial rep.1.1
    obtain ⟨low, eq⟩ := (ssh.represented_iff hm hr).mp (represented_iff.mp rep)
    exact ⟨ordinals.le.mpr (ord_le_ord.mpr low), by rw [eq]⟩
  rintro ⟨low, rfl⟩
  exact represented_iff.mpr ((ssh.represented_iff hm hr).mpr
    ⟨ord_le_ord.mp (ordinals.le.mp low), rfl⟩)

/-- A second direct reading of SSH, this time through the class of
represented lengths in the object theory. -/
theorem sshOfRepresentations (no : ¬ HasInnerMeasurable.{u}) : ShelahStrong.{u} :=
  pp_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) pp_derives)

end InfinitaryCombinatorics.DoddJensen.Products
