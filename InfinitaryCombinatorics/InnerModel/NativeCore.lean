import InfinitaryCombinatorics.InnerModel.CoreBounds
import InfinitaryCombinatorics.InnerModel.CoreGraphs
import InfinitaryCombinatorics.InnerModel.NativeCover

/-! # Reading the core comparisons on native ordinals

The ordinal δ that realizes the minimum in K need not be an initial
ordinal in V. The bounds below therefore use δ.card throughout.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u

/-- Comparison at every limit ordinal, including existence in the core. -/
def CoreCofinalityBounds : Prop :=
  ∀ α : Ordinal.{u}, Order.IsSuccLimit α →
    (∃ δ, CofinalityInCore α δ) ∧
      ∀ δ, CofinalityInCore α δ → α.cof ≤ δ.card ∧ δ.card ≤ max ℵ₁ α.cof

/-- The singular cardinal stays singular and its entire successor
interval is detected by injection graphs belonging to K. -/
def CoreSingularSuccessors : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular →
    (∃ δ < κ.ord, CofinalityInCore κ.ord δ) ∧ SuccessorInCore κ.ord (Order.succ κ).ord

theorem coreBounds_native_iff :
    V.{u}.SatisfiesSentence coreBounds ↔ CoreCofinalityBounds.{u} := by
  rw [coreBounds_iff zf]
  constructor
  · intro h α lim
    have cf := (cofinality_iff (ordinalLimit_iff.mpr lim) (d := ordinals.val α.cof.ord)).mpr rfl
    obtain ⟨⟨x, cx⟩, bounds⟩ := h _ _ _ ordinals.omega cf
    obtain ⟨δ, rfl⟩ := all_ordinals cx.1
    refine ⟨⟨δ, coreCofinality_native_iff.mp cx⟩, fun d hd => ?_⟩
    obtain ⟨lo, hi⟩ := bounds _ (coreCofinality_native_iff.mpr hd)
    have big : ℵ₀ < max ℵ₁ α.cof := aleph_one_le_iff.mp (le_max_left _ _)
    have ub := hi _ (nativeUncountable big) (ordinals.le.mpr (ord_le_ord.mpr (le_max_right _ _)))
    exact ⟨by simpa only [card_ord] using card_le_iff.mp lo,
      by simpa only [card_ord] using card_le_iff.mp ub⟩
  · intro h w a v hw cf
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨_, seq⟩ := cf.hasCofinalSequence
    obtain ⟨α, rfl⟩ := all_ordinals seq.isLimitOrdinal.1
    obtain rfl := cofinality_read cf
    obtain ⟨⟨δ, hδ⟩, bounds⟩ := h α (ordinalLimit_iff.mp seq.isLimitOrdinal)
    refine ⟨⟨_, coreCofinality_native_iff.mpr hδ⟩, fun d hd => ?_⟩
    obtain ⟨β, rfl⟩ := all_ordinals hd.1
    obtain ⟨lo, hi⟩ := bounds β (coreCofinality_native_iff.mp hd)
    refine ⟨card_le_iff.mpr (by simpa only [card_ord] using lo), fun m cm le => ?_⟩
    obtain ⟨μ, rfl⟩ := initial cm.1
    have big := aleph_one_le_iff.mpr (omega0_lt_ord.mp (ordinals.lt.mp cm.2))
    apply card_le_iff.mpr
    rw [card_ord]
    exact hi.trans (max_le big (ord_le_ord.mp (ordinals.le.mp le)))

theorem coreSuccessors_native_iff :
    V.{u}.SatisfiesSentence coreSuccessors ↔ CoreSingularSuccessors.{u} := by
  rw [coreSuccessors_iff zf]
  constructor
  · intro h κ sing
    have lim := ordinalLimit_iff.mpr (isSuccLimit_ord sing.aleph0_le)
    obtain ⟨⟨d, dk, hd⟩, next⟩ := h _ _ _ _ ordinals.omega (ordinals.cardinal κ)
      ((cofinality_iff lim).mpr rfl) (ordinals.into (ord_lt_ord.mpr sing.cof_ord_lt)) (hartogs κ)
    obtain ⟨δ, lt, rfl⟩ := (ordinals.members _ _).mp dk
    exact ⟨⟨δ, lt, coreCofinality_native_iff.mp hd⟩, coreHartogs_native_iff.mp next⟩
  · intro h w a v t hw ca cf va next
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial ca
    obtain rfl := cofinality_read cf
    have big := dj_singular_uncountable_l zf ordinals.omega
      (show V.IsSingularCardinal (pairs zf) (ordinals.val κ.ord) from ⟨ca, _, va, cf⟩)
    have sing : κ.IsSingular :=
      ⟨(omega0_lt_ord.mp (ordinals.lt.mp big)).le, (ord_lt_ord.mp (ordinals.lt.mp va)).ne⟩
    obtain ⟨⟨δ, lt, co⟩, hg⟩ := h κ sing
    rw [unique_hartogs next (hartogs κ)]
    exact ⟨⟨_, ordinals.into lt, coreCofinality_native_iff.mpr co⟩, coreHartogs_native_iff.mpr hg⟩

theorem coreBounds_from_derivation (no : ¬ HasInnerMeasurable.{u}) :
    CoreCofinalityBounds.{u} :=
  coreBounds_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) coreBounds_derives)

theorem coreSuccessors_from_derivation (no : ¬ HasInnerMeasurable.{u}) :
    CoreSingularSuccessors.{u} :=
  coreSuccessors_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) coreSuccessors_derives)

variable {α δ : Ordinal.{u}} {κ : Cardinal.{u}}

theorem CofinalityInCore.size (h : CofinalityInCore α δ) (no : ¬ HasInnerMeasurable.{u})
    (unc : ℵ₀ < α.cof) : δ.card = α.cof := by
  obtain ⟨lo, hi⟩ := (coreBounds_from_derivation no α h.1).2 δ h
  exact (hi.trans (max_le (aleph_one_le_iff.mpr unc) le_rfl)).antisymm lo

theorem CofinalityInCore.large (h : CofinalityInCore α δ) (no : ¬ HasInnerMeasurable.{u})
    (big : ℵ₁ < δ.card) : δ.card = α.cof := by
  obtain ⟨lo, hi⟩ := (coreBounds_from_derivation no α h.1).2 δ h
  exact ((le_max_iff.mp hi).resolve_left big.not_ge).antisymm lo

/-- Ambient cofinality of an uncollapsed or collapsed regular of K. -/
theorem core_regular_cof (no : ¬ HasInnerMeasurable.{u}) (reg : CofinalityInCore α α)
    (big : ℵ₁ < α.card) : α.cof = α.card := (reg.large no big).symm

/-- A single missing injection in the successor interval gives a
witness to the inner-model lower bound. -/
theorem innerMeasurable_of_missing_core_map (sing : κ.IsSingular)
    (below : α < (Order.succ κ).ord)
    (fail : ∀ f : α.ToType ↪ κ.ord.ToType, ¬ InCore (injection f)) :
    HasInnerMeasurable.{u} := by
  apply hasInnerMeasurable_iff.mpr
  apply (implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc
    coreSuccessors_failure_derives)
  apply (negated_iff _).mpr
  intro h
  obtain ⟨f, hf⟩ := ((coreSuccessors_native_iff.mp h κ sing).2 α).mp below
  exact fail f hf

end InfinitaryCombinatorics.DoddJensen
