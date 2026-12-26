import InfinitaryCombinatorics.InnerModel.Guessing.Countable
import InfinitaryCombinatorics.InnerModel.NativeInclusion
import InfinitaryCombinatorics.PCF.ShelahGuessingGlobal

/-! # Full-graph interpretation of the countable covering formula -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u

/-- Reading the exact minimum, with equality at ω on the jump side. -/
theorem countable_native_iff :
    V.{u}.SatisfiesSentence countableFormula ↔ PCF.CountableCoverFormula.{u} := by
  rw [countable_iff zf]
  constructor
  · intro h κ hk
    have inf := ordinals.infinite hk.le
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) inf
    have b := h _ _ _ _ ordinals.omega (nativeUncountable hk)
      ((cofinality_iff lim).mpr rfl) (hartogs κ)
    rw [← ord_aleph0] at b
    split
    · next hc =>
        exact (minimumBlocks_iff le_rfl hk.le).mp (b.1 (ordinals.le.mpr (ord_le_ord.mpr hc.le)))
    · next hn =>
        have hl := (isRegular_cof (isSuccLimit_ord hk.le)).aleph0_le.lt_of_ne' hn
        exact (minimumBlocks_iff le_rfl hk.le).mp (b.2 (ordinals.into (ord_lt_ord.mpr hl)))
  intro h w a d t hw ck cf next
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ,rfl⟩ := initial ck.1
  obtain rfl := cofinality_read cf
  have hk := omega0_lt_ord.mp (ordinals.lt.mp ck.2)
  rw [unique_hartogs next (hartogs κ),← ord_aleph0]
  have e := h κ hk
  have hi := (isRegular_cof (isSuccLimit_ord hk.le)).aleph0_le
  exact ⟨fun le => (minimumBlocks_iff le_rfl hk.le).mpr
    (e.trans (ite_eq_left (le_antisymm (ord_le_ord.mp (ordinals.le.mp le)) hi))),
    fun lt => (minimumBlocks_iff le_rfl hk.le).mpr
      (e.trans (ite_eq_right (ord_lt_ord.mp (ordinals.lt.mp lt)).ne'))⟩

/-- Apply the object derivation in the full small-graph universe, then
use the countable formula in the original host universe. -/
theorem pr_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) {κ μ : Cardinal.{u}}
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : ShelahGuessing.Pr μ κ :=
  (countable_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) countable_derives)).pr hk hm hc

end InfinitaryCombinatorics.DoddJensen.Guessing
