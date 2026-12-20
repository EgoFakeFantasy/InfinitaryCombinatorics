import InfinitaryCombinatorics.InnerModel.Powers
import InfinitaryCombinatorics.InnerModel.NativeArithmetic
import InfinitaryCombinatorics.InnerModel.NativeInclusion
import InfinitaryCombinatorics.PCF.SubsetPowers

/-! # Reading the unrestricted power formula

The lower and upper inequalities in the object language refer to all
subsets of μ and all functions μ → κ. Both presentations are onto.
-/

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
variable {κ μ θ : Cardinal.{u}} {P F : V.{u}.Domain}

theorem maxSize_iff (pow : V.IsPowerSetOf P (ordinals.val μ.ord))
    (sp : V.IsFunctionSpace (pairs zf) F (ordinals.val μ.ord) (ordinals.val κ.ord))
    (θ : Cardinal.{u}) :
    MaxSize (pairs zf) F (ordinals.val θ.ord) P ↔ κ ^ μ = max θ (2 ^ μ) := by
  let e := Presents.ordinal θ.ord
  let f := (Presents.ordinal _).maps (Presents.ordinal _) sp
  let p := Presents.powerset pow
  unfold MaxSize
  rw [e.le_iff f, p.le_iff f, f.le_iff e, f.le_iff p]
  simp only [mk_arrow, lift_id, mk_ord_toType, mk_set]
  exact ⟨fun h => le_antisymm (le_max_iff.mpr h.2.2) (max_le h.1 h.2.1),
    fun h => ⟨(le_max_left _ _).trans h.ge, (le_max_right _ _).trans h.ge,
      le_max_iff.mp h.le⟩⟩

/-- All infinite exponents, including those at which 2^μ dominates. -/
theorem powers_native_iff :
    V.{u}.SatisfiesSentence powers ↔ ∀ κ μ : Cardinal.{u}, ℵ₀ ≤ μ → μ < κ →
      κ ^ μ = max (if κ.ord.cof ≤ μ then Order.succ κ else κ) (2 ^ μ) := by
  rw [powers_iff_models zf]
  constructor
  · intro h κ μ hm mk
    have inf := ordinals.infinite (hm.trans mk.le)
    have lim := ZF.infiniteCardinal_isLimitOrdinal zf (pairs zf) ordinals.omega
      (ZF.omega_cardinal_l (pairs zf) zf ordinals.omega) inf
    obtain ⟨P, pow⟩ := ZF.exists_powerSet zf (ordinals.val μ.ord)
    obtain ⟨F, sp⟩ := ZF.exists_functionSpace zf (pairs zf)
      (ordinals.val μ.ord) (ordinals.val κ.ord)
    have v := h _ _ _ _ _ _ _ ordinals.omega (nativeUncountable (hm.trans_lt mk))
      (ordinals.infinite hm) (ordinals.into (ord_lt_ord.mpr mk))
      ((cofinality_iff lim).mpr rfl) (hartogs κ) pow sp
    split
    · next le => exact (maxSize_iff pow sp _).mp (v.1 (ordinals.le.mpr (ord_le_ord.mpr le)))
    · next lt =>
      exact (maxSize_iff pow sp _).mp (v.2 (ordinals.into (ord_lt_ord.mpr (lt_of_not_ge lt))))
  intro h w a b d t P F hw ck cm ba cf next pow sp
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ, rfl⟩ := initial ck.1
  obtain ⟨μ, rfl⟩ := initial cm.1
  obtain rfl := cofinality_read cf
  have hm := card_le_iff.mp cm.2
  rw [← ord_aleph0, card_ord, card_ord] at hm
  have mk := ord_lt_ord.mp (ordinals.lt.mp ba)
  rw [unique_hartogs next (hartogs κ)]
  have e := h κ μ hm mk
  constructor
  · intro le
    rw [ite_eq_left (ord_le_ord.mp (ordinals.le.mp le))] at e
    exact (maxSize_iff pow sp _).mpr e
  · intro lt
    rw [ite_eq_right (ord_lt_ord.mp (ordinals.lt.mp lt)).not_ge] at e
    exact (maxSize_iff pow sp _).mpr e

theorem power_from_derivation (no : ¬ HasInnerMeasurable.{u}) (hm : ℵ₀ ≤ μ) (mk : μ < κ) :
    κ ^ μ = max (if κ.ord.cof ≤ μ then Order.succ κ else κ) (2 ^ μ) :=
  powers_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) powers_derives)
    κ μ hm mk

/-- The independent native proof goes back through the original PCF
cofinality formula. This direction needs no hypothesis about inner models. -/
theorem powers_of_inclusion (h : V.{u}.SatisfiesSentence inclusion) :
    V.{u}.SatisfiesSentence powers := by
  apply powers_native_iff.mpr
  intro κ μ hm mk
  have e := power_eq_cof_max (X := Point κ) hm (mk.trans_eq (mk_ord_toType κ).symm)
  rwa [mk_ord_toType, inclusion_points_iff.mp h κ μ hm mk] at e

end InfinitaryCombinatorics.DoddJensen
