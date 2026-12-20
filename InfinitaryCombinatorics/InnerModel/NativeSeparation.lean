import InfinitaryCombinatorics.InnerModel.StarSeparation
import InfinitaryCombinatorics.InnerModel.ReadOrdinary
import InfinitaryCombinatorics.InnerModel.NativeCover

/-! # Both sides of Tsaban's equivalence in the graph universe

Read the two sentences separately. Thus the equivalence transfers
without first using SSH or the native separation result.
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

theorem bd_native_iff :
    V.{0}.SatisfiesSentence bdSentence ↔ boundingNumber < dominatingNumber := by
  rw [bd_iff_models zf]
  constructor
  · rintro ⟨w, N, b, d, hw, sp, bc, hb, dc, hd, bd⟩
    obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
    rw [bounding_read sp bc hb, dominating_read sp dc hd] at bd
    exact ord_lt_ord.mp (ordinals.lt.mp bd)
  intro gap
  obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
  exact ⟨_, N, _, _, ordinals.omega, sp, ordinals.cardinal _, bounding_realized sp,
    ordinals.cardinal _, dominating_realized sp, ordinals.into (ord_lt_ord.mpr gap)⟩

theorem indexFamily (A : Set (Set ℕ)) : Nonempty (Presents A (ordinals.val (#A).ord)) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #A)
  exact ⟨(Presents.ordinal _).reindex e⟩

theorem strong_read {A : Set (Set ℕ)} {κ : Cardinal.{0}} {N D z t : V.{0}.Domain} {d : Test}
    (a : Presents A (ordinals.val κ.ord)) (size : #A = κ)
    (pow : V.IsPowerSetOf D naturals) (sp : V.IsFunctionSpace (pairs zf) N naturals naturals)
    (ad : ADFamily A) (zw : V.mem z naturals) (mode : Mode t d) :
    StarRows (pairs zf) naturals N (ordinals.val κ.ord) (adCode a pow) z t ↔ Strong d (PsiSpace A) := by
  have seq := (ad_iff a pow).mpr ad
  rw [strong_iff ad.1, size]
  cases d with
  | menger =>
    exact (menger_iff_d sg_project_zfc ordinals.omega sp (ordinals.cardinal _)
      (dominating_realized sp) (ordinals.cardinal _) seq mode (fun h => (h zw).elim)).trans
      (ordinals.lt.trans ord_lt_ord)
  | hurewicz =>
    exact (hurewicz_iff_b sg_project_zfc ordinals.omega sp (ordinals.cardinal _)
      (bounding_realized sp) (ordinals.cardinal _) seq mode (fun h => (h zw).elim)).trans
      (ordinals.lt.trans ord_lt_ord)

theorem separated_native_iff :
    V.{0}.SatisfiesSentence separatedSentence ↔
      ∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
        ¬ Ordinary .hurewicz (PsiSpace A) := by
  rw [separated_iff_models zf]
  constructor
  · rintro ⟨w, N, D, k, R, z, hw, sp, pow, inf, ad, zw, yes, no⟩
    obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
    obtain ⟨κ, rfl⟩ := initial inf.1
    obtain ⟨A, a, size, rfl, ha⟩ := ad_read pow ad
    have lo := card_le_iff.mp inf.2
    change Ordinal.omega0.card ≤ κ.ord.card at lo
    rw [← ord_aleph0, card_ord, card_ord, ← size] at lo
    have hi : A.Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp lo)
    exact ⟨A, ⟨hi, ha⟩, (strong_read a size pow sp ha zw (d := .menger) (t := z) zw).mp yes,
      fun h => no ((ordinary_read a pow sp ha hi.nonempty (d := .hurewicz)
        (t := naturals) (KP.mem_irrefl_d (ZF.modelsKP zf) _)).mpr h)⟩
  rintro ⟨A, ⟨hi, ha⟩, yes, no⟩
  obtain ⟨D, pow⟩ := ZF.exists_powerSet zf naturals
  obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
  obtain ⟨a⟩ := indexFamily A
  have lo := aleph0_le_mk_iff.mpr (infinite_coe_iff.mpr hi)
  have zw := natPresentation.point 0
  refine ⟨_, N, D, _, _, _, ordinals.omega, sp, pow, ordinals.infinite lo, (ad_iff a pow).mpr ha, zw,
    (strong_read a rfl pow sp ha zw (d := .menger) (t := _) zw).mpr yes, ?_⟩
  exact fun h => no ((ordinary_read a pow sp ha hi.nonempty (d := .hurewicz)
    (t := naturals) (KP.mem_irrefl_d (ZF.modelsKP zf) _)).mp h)

/-- The two implications are consumed independently using soundness.
Only construction of the separating space uses the anti-large-cardinal
hypothesis. -/
theorem tsaban_from_derivations (no : ¬ HasInnerMeasurable.{0}) :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber := by
  rw [← bd_native_iff, ← separated_native_iff]
  exact ⟨(implication_iff _ _).mp (FirstOrderSemantics.sound_l sg_project_zfc separation_bd_derives),
    (implication_iff _ _).mp
      (FirstOrderSemantics.sound_l (nativeModels no) bd_separation_derives)⟩

end InfinitaryCombinatorics.DoddJensen
