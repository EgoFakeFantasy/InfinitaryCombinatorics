import InfinitaryCombinatorics.InnerModel.SingularArithmetic
import InfinitaryCombinatorics.InnerModel.SmallPowers
import InfinitaryCombinatorics.InnerModel.SmallCofinality
import InfinitaryCombinatorics.InnerModel.NativeCover

/-! # Two-sided interpretation of the singular cardinals hypothesis -/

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
variable {κ δ : Cardinal.{u}} {P F : V.{u}.Domain}

theorem smallPower_iff (pow : V.IsPowerSetOf P (ordinals.val δ.ord)) :
    (¬ V.CardinalLessOrEqual (pairs zf) (ordinals.val κ.ord) P) ↔ 2 ^ δ < κ := by
  rw [(Presents.ordinal _).le_iff (Presents.powerset pow), mk_set, mk_ord_toType,
    mk_ord_toType, not_le]

theorem powerValue_iff (sp : V.IsFunctionSpace (pairs zf) F
    (ordinals.val δ.ord) (ordinals.val κ.ord)) (τ : Cardinal.{u}) :
    V.Equinumerous (pairs zf) F (ordinals.val τ.ord) ↔ κ ^ δ = τ := by
  rw [((Presents.ordinal _).maps (Presents.ordinal _) sp).equinumerous_iff
    (Presents.ordinal _)]
  simp only [mk_arrow, lift_id, mk_ord_toType]

/-- The object sentence uses actual sets, cofinal sequences and
Hartogs numbers. Reading it back gives precisely the exponent form. -/
theorem sch_native_iff :
    V.{u}.SatisfiesSentence schSentence ↔ SingularCardinalHypothesis.{u} := by
  rw [sch_iff zf]
  constructor
  · intro h κ hk small
    have ki := ordinals.infinite hk.aleph0_le
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) ki
    obtain ⟨P, pow⟩ := ZF.exists_powerSet zf (ordinals.val κ.ord.cof.ord)
    obtain ⟨F, sp⟩ := ZF.exists_functionSpace zf (pairs zf)
      (ordinals.val κ.ord.cof.ord) (ordinals.val κ.ord)
    exact (powerValue_iff sp _).mp (h _ _ _ _ _ _ ordinals.omega ki
      ((cofinality_iff lim).mpr rfl) (ordinals.into (ord_lt_ord.mpr hk.cof_ord_lt))
      pow ((smallPower_iff pow).mpr small) (hartogs κ) sp)
  · intro h w a d t P F hw ha cf da pow small next sp
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial ha.1
    obtain rfl := cofinality_read cf
    have wk := card_le_iff.mp ha.2
    rw [← ord_aleph0, card_ord, card_ord] at wk
    have hk : κ.IsSingular := ⟨wk, (ord_lt_ord.mp (ordinals.lt.mp da)).ne⟩
    rw [unique_hartogs next (hartogs κ)]
    exact (powerValue_iff sp _).mpr (h κ hk ((smallPower_iff pow).mp small))

theorem sch_from_derivation (no : ¬ HasInnerMeasurable.{u}) :
    SingularCardinalHypothesis.{u} :=
  sch_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) sch_derives)

theorem failure_in_graph_iff :
    V.{u}.SatisfiesSentence (implication (negated schSentence) innerMeasurable) ↔
      (¬ SingularCardinalHypothesis.{u} → HasInnerMeasurable.{u}) := by
  rw [implication_iff, negated_iff, sch_native_iff, hasInnerMeasurable_iff]

end InfinitaryCombinatorics.DoddJensen
