import InfinitaryCombinatorics.InnerModel.Tables.ReadGap
import InfinitaryCombinatorics.InnerModel.Tables.ReadFactorization

/-! # Tsaban's finite-successor criterion in the original table space

The semantic reading uses every small carrier X of the given size.
The hypothesis on inner models enters only the sufficiency direction.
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

theorem product_read {γ : Cardinal.{0}} :
    Product (pairs zf) naturals (ordinals.val dominatingNumber.ord)
      (ordinals.val γ.ord) ↔
      ∀ X : Type, Infinite X → #X ≤ γ → Order.cof (Table X) = dominatingNumber * #X := by
  have hd := (aleph0_lt_boundingNumber.trans_le bounding_le_dominating).le
  constructor
  · intro h X inst le
    obtain ⟨e⟩ := Products.presentType X
    obtain ⟨D, pow⟩ := ZF.exists_powerSet zf (ordinals.val (#X).ord)
    have lo := aleph0_le_mk X
    have wk : V.MemberSubset naturals (ordinals.val (#X).ord) := by
      unfold naturals
      rw [← ord_aleph0]
      exact ordinals.le.mpr (ord_le_ord.mpr lo)
    have test (t : Cardinal.{0}) : Order.cof (Table X) ≤ t ↔ max dominatingNumber #X ≤ t := by
      rw [← rowBound_read e pow t, h _ D _ (ordinals.cardinal _) wk
        (ordinals.le.mpr (ord_le_ord.mpr le)) pow (ordinals.cardinal _), max_le_iff]
      exact and_congr (ordinals.le.trans ord_le_ord) (ordinals.le.trans ord_le_ord)
    rw [mul_eq_max hd lo]
    exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)
  intro h k D t ck wk kc pow ct
  obtain ⟨κ, rfl⟩ := initial ck
  obtain ⟨θ, rfl⟩ := initial ct
  unfold naturals at wk
  rw [← ord_aleph0] at wk
  have lo := ord_le_ord.mp (ordinals.le.mp wk)
  have le := ord_le_ord.mp (ordinals.le.mp kc)
  let e := Presents.ordinal κ.ord
  have hi : ℵ₀ ≤ #κ.ord.ToType := lo.trans_eq (mk_ord_toType _).symm
  have hc : #κ.ord.ToType ≤ γ := (mk_ord_toType _).trans_le le
  rw [rowBound_read e pow θ, h _ (aleph0_le_mk_iff.mp hi) hc, mk_ord_toType,
    mul_eq_max hd lo, max_le_iff]
  exact and_congr (ordinals.le.trans ord_le_ord).symm (ordinals.le.trans ord_le_ord).symm

theorem small_native_iff : V.{0}.SatisfiesSentence belowDominating ↔
    ∀ X : Type, Infinite X → #X ≤ dominatingNumber → Order.cof (Table X) = dominatingNumber := by
  have e (X : Type) (hx : Infinite X) (hi : #X ≤ dominatingNumber) :
      dominatingNumber * #X = dominatingNumber :=
    (mul_eq_max (aleph0_lt_boundingNumber.trans_le bounding_le_dominating).le
      (aleph0_le_mk X)).trans (max_eq_left hi)
  rw [small_iff_models zf]
  constructor
  · intro h X hx le
    obtain ⟨N, sp⟩ := ZF.exists_functionSpace zf (pairs zf) naturals naturals
    have p := h _ N _ ordinals.omega sp (ordinals.cardinal _) (dominating_realized sp)
    exact (product_read.mp p X hx le).trans (e X hx le)
  intro h w N d hw sp cd hd
  obtain rfl := hw.eq_l zf.1 (show V.IsOmega naturals from ordinals.omega)
  rw [dominating_read sp cd hd]
  exact product_read.mpr fun X hx hi => (h X hx hi).trans (e X hx hi).symm

theorem table_below_from_derivation (no : ¬ HasInnerMeasurable.{0}) {X : Type} [Infinite X]
    (h : #X ≤ dominatingNumber) : Order.cof (Table X) = dominatingNumber :=
  small_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) small_derives) X ‹_› h

theorem product_native_iff :
    V.{0}.SatisfiesSentence tableProduct ↔
      ∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X := by
  rw [product_iff_models zf, ← product_read (γ := 𝔠)]
  constructor
  · intro h
    obtain ⟨N, P, data⟩ := data_exists
    exact h _ N P _ _ data
  intro h w N P d c data
  obtain ⟨rfl, rfl, rfl⟩ := normalize data
  exact h

theorem finite_gap_necessary
    (h : ∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X) :
    ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber :=
  gap_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc product_gap_derives) (product_native_iff.mpr h))

theorem tsaban_3_2_from_derivations (no : ¬ HasInnerMeasurable.{0}) :
    (∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X) ↔
      ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber := by
  refine ⟨finite_gap_necessary, ?_⟩
  intro h
  exact product_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l (nativeModels no) gap_product_derives) (gap_native_iff.mpr h))

end InfinitaryCombinatorics.DoddJensen.Tables
