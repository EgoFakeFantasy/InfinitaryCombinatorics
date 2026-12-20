import InfinitaryCombinatorics.InnerModel.NativeSeparation
import InfinitaryCombinatorics.InnerModel.SmallCofinality

/-! # Star selection with arbitrary open covers

The graph interpretation uses the same family for the two tests.
The quantified cofinality in the object statement reads as the
cofinality of the actual size of that family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open YesMetaZFC.SetTheory.Combinatorics Invariants
open YesMetaZFC.SetTheory.Ideal TBE TBE.PsiSpace TBE.PsiSpace.Stars

theorem stars_native_iff :
    V.{0}.SatisfiesSentence stars ↔ ∀ A : Set (Set ℕ), ADFamily A → ℵ₀ < (#A).ord.cof →
      (Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber) ∧
      (Ordinary .hurewicz (PsiSpace A) ↔ #A < boundingNumber) := by
  rw [stars_iff_models zf]
  constructor
  · intro law A ha hc
    have hi := hc.trans_le (Ordinal.cof_ord_le _)
    have ab := (infinite_coe_iff.mp (aleph0_le_mk_iff.mp hi.le)).nonempty
    obtain ⟨D, pow⟩ := ZF.exists_powerSet zf naturals
    obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
    obtain ⟨a⟩ := indexFamily A
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite hi.le)
    have m := natPresentation.point 0
    have raw := law _ D N _ _ _ _ _ _ ordinals.omega pow sp (ordinals.cardinal _)
      (bounding_realized sp) (ordinals.cardinal _) (dominating_realized sp)
      (nativeUncountable hi) ((cofinality_iff lim).mpr rfl)
      (ordinals.into (omega0_lt_ord.mpr hc)) ((ad_iff a pow).mpr ha) m
    have hm := ordinary_read a pow sp ha ab (t := natPresentation.code 0) (d := .menger) m
    have hh := ordinary_read a pow sp ha ab (t := naturals) (d := .hurewicz)
      (KP.mem_irrefl_d (ZF.modelsKP zf) _)
    exact ⟨hm.symm.trans (raw.1.trans (ordinals.lt.trans ord_lt_ord)),
      hh.symm.trans (raw.2.trans (ordinals.lt.trans ord_lt_ord))⟩
  intro all w D N b d k ν R z hw pow sp bc hb dc hd ck cf high ad zw
  obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
  obtain ⟨κ, rfl⟩ := initial ck.1
  obtain rfl := cofinality_read cf
  obtain ⟨A, a, size, rfl, ha⟩ := ad_read pow ad
  obtain rfl := size
  have hc : ℵ₀ < (#A).ord.cof := omega0_lt_ord.mp (ordinals.lt.mp high)
  have ab := (infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hc.trans_le (Ordinal.cof_ord_le _)).le)).nonempty
  have hm := ordinary_read a pow sp ha ab (t := z) (d := .menger) zw
  have hh := ordinary_read a pow sp ha ab (t := naturals) (d := .hurewicz)
    (KP.mem_irrefl_d (ZF.modelsKP zf) _)
  have raw := all A ha hc
  rw [bounding_read sp bc hb, dominating_read sp dc hd]
  exact ⟨hm.trans (raw.1.trans (ordinals.lt.trans ord_lt_ord).symm),
    hh.trans (raw.2.trans (ordinals.lt.trans ord_lt_ord).symm)⟩

theorem stars_from_derivation (no : ¬ HasInnerMeasurable.{0}) {A : Set (Set ℕ)}
    (ad : ADFamily A) (high : ℵ₀ < (#A).ord.cof) :
    (Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber) ∧
    (Ordinary .hurewicz (PsiSpace A) ↔ #A < boundingNumber) :=
  stars_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) stars_derives) A ad high

end InfinitaryCombinatorics.DoddJensen
