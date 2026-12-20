import InfinitaryCombinatorics.InnerModel.Tables.Factorization
import InfinitaryCombinatorics.InnerModel.Tables.ReadData
import InfinitaryCombinatorics.InnerModel.NativeCover

/-! # Transfer the table formula without restricting the carrier

Use the actual cofinality of countable subsets of X. Moving the
cover between X and its initial ordinal uses PCF.CoverBound.pullback
in both directions, also when X is countably infinite.
-/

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

theorem supports_read {X : Type} {κ : Cardinal.{0}} (e : #X = κ) (lo : ℵ₀ ≤ κ)
    (t : Cardinal.{0}) :
    Blocks (pairs zf) (ordinals.val κ.ord) naturals (ordinals.val t.ord) ↔
      supportCof X ≤ t := by
  have size : #(Point κ) = #X := (mk_ord_toType κ).trans e.symm
  have spec := covSize_spec (X := X) (κ := ℵ₀) le_rfl one_lt_two
  unfold naturals supportCof
  rw [← ord_aleph0, blocks_iff le_rfl lo, fixedSets_cof le_rfl (lo.trans_eq e.symm)]
  refine ⟨fun h => spec.2 (h.pullback size.ge), ?_⟩
  intro h
  obtain ⟨P, sz, base⟩ := spec.1
  exact CoverBound.pullback (Y := X) ⟨P, sz.trans h, base⟩ size.le

theorem factor_native_iff : V.{0}.SatisfiesSentence factorization ↔
    ∀ X : Type, Infinite X → Order.cof (Table X) = max dominatingNumber (supportCof X) := by
  rw [factor_iff_models zf]
  constructor
  · intro h X hx
    obtain ⟨e⟩ := Products.presentType X
    obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
    obtain ⟨D, pow⟩ := ZF.exists_powerSet zf (ordinals.val (#X).ord)
    have wk : V.MemberSubset naturals (ordinals.val (#X).ord) := by
      unfold naturals
      rw [← ord_aleph0]
      exact ordinals.le.mpr (ord_le_ord.mpr (aleph0_le_mk X))
    have test t : Order.cof (Table X) ≤ t ↔ max dominatingNumber (supportCof X) ≤ t := by
      rw [← rowBound_read e pow t, h _ N _ _ D _ ordinals.omega sp (ordinals.cardinal _)
        (dominating_realized sp) (ordinals.cardinal _) wk pow (ordinals.cardinal _), max_le_iff]
      exact and_congr (ordinals.le.trans ord_le_ord) (supports_read (X := X) rfl (aleph0_le_mk X) t)
    exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)
  intro h w N d k D t hw sp cd hd ck wk pow ct
  obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
  obtain ⟨κ, rfl⟩ := initial ck
  obtain ⟨θ, rfl⟩ := initial ct
  unfold naturals at wk
  rw [← ord_aleph0] at wk
  have lo := ord_le_ord.mp (ordinals.le.mp wk)
  have hi : ℵ₀ ≤ #κ.ord.ToType := lo.trans_eq (mk_ord_toType _).symm
  rw [dominating_read sp cd hd, rowBound_read (Presents.ordinal _) pow θ,
    h _ (aleph0_le_mk_iff.mp hi), max_le_iff]
  exact and_congr (ordinals.le.trans ord_le_ord).symm
    (supports_read (mk_ord_toType κ) lo θ).symm

end InfinitaryCombinatorics.DoddJensen.Tables
