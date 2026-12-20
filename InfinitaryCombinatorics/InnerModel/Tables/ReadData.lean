import InfinitaryCombinatorics.InnerModel.Tables.ReadCof
import InfinitaryCombinatorics.InnerModel.ReadBaire

/-! # The three cardinal parameters of the product law -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open YesMetaZFC.SetTheory.Combinatorics Invariants PCF TBE.PsiSpace.Stars

theorem continuum_iff {P : V.{0}.Domain} (pow : V.IsPowerSetOf P naturals) (c : Cardinal.{0}) :
    V.IsCardinalOf (pairs zf) (ordinals.val c.ord) P ↔ c = 𝔠 := by
  unfold Structure.IsCardinalOf
  rw [and_iff_right (ordinals.cardinal c), (Presents.ordinal _).equinumerous_iff
    (natPresentation.subsets pow), mk_ord_toType, mk_set, mk_nat]
  exact Iff.rfl

theorem normalize {w N P d c : V.{0}.Domain} (h : Data (pairs zf) w N P d c) :
    w = naturals ∧ d = ordinals.val dominatingNumber.ord ∧ c = ordinals.val (𝔠 : Cardinal.{0}).ord := by
  obtain ⟨hw, sp, pow, cd, hd, cc⟩ := h
  obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
  obtain ⟨θ, rfl⟩ := initial cc.1
  exact ⟨rfl, dominating_read sp cd hd, by rw [(continuum_iff pow θ).mp cc]⟩

theorem data_exists :
    ∃ N P, Data (pairs zf) naturals N P (ordinals.val dominatingNumber.ord) (ordinals.val (𝔠 : Cardinal.{0}).ord) := by
  obtain ⟨P, pow⟩ := ZF.exists_powerSet zf naturals
  obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
  exact ⟨N, P, ordinals.omega, sp, pow, ordinals.cardinal _, dominating_realized sp,
    (continuum_iff pow _).mpr rfl⟩

theorem boundCof_native_iff :
    V.{0}.SatisfiesSentence boundCof ↔ boundingNumber ≤ dominatingNumber.ord.cof := by
  rw [boundCof_iff_models zf]
  constructor
  · intro h
    obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
    have inf := (aleph0_lt_boundingNumber.trans_le bounding_le_dominating).le
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) (ordinals.infinite inf)
    exact ord_le_ord.mp (ordinals.le.mp (h _ _ _ _ _ ordinals.omega sp
      (ordinals.cardinal _) (bounding_realized sp) (ordinals.cardinal _) (dominating_realized sp)
      ((cofinality_iff lim).mpr rfl)))
  intro h w N b d δ hw sp cb hb cd hd cf
  obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
  rw [dominating_read sp cd hd] at cf
  rw [bounding_read sp cb hb, cofinality_read cf]
  exact ordinals.le.mpr (ord_le_ord.mpr h)

end InfinitaryCombinatorics.DoddJensen.Tables
