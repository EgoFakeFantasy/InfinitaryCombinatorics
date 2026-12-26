import InfinitaryCombinatorics.InnerModel.NativeCoreSquare
import InfinitaryCombinatorics.InnerModel.NativeCharts

/-! # Agreement and square on native cardinals

The power comparison uses all native subsets whose codes are in K.
The conclusion mentions one constructible sequence at the ambient
successor, so it can also feed the native square consequences.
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


variable {κ : Cardinal.{u}}

def SameSubsets (κ : Cardinal.{u}) : Prop :=
  ∀ X : Set κ.ord.ToType, InCore (subset X) → L_d (M := V) (subset X)

def PowerComparison : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ < κ → ∀ θ : Ordinal.{u}, SuccessorInCore κ.ord θ →
    ∀ H : V.{u}.Domain, (∀ x, V.mem x H ↔ HereditarilyInCore θ x) →
      (SameSubsets κ ↔ ∀ x, V.mem x H → L_d x) ∧
      ((∀ x, V.mem x H → L_d x) ↔ L_d H) ∧
      (SameSubsets κ → SuccessorInL κ.ord θ ∧ SquareInL κ.ord θ)

def SquareFromAgreement : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → SameSubsets κ →
    SuccessorInL κ.ord (Order.succ κ).ord ∧ SquareInL κ.ord (Order.succ κ).ord

theorem sameSubsets_iff :
    CorePowerAgreement (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val κ.ord) ↔ SameSubsets κ := by
  constructor
  · exact fun h X cx => h _ cx (inOrdinal X)
  · intro h Y cy sub
    have eq := subset_row sub
    have hit := h (ordinals.row κ.ord Y) (show InCore (subset (ordinals.row κ.ord Y)) from eq.symm ▸ cy)
    exact eq ▸ hit

theorem powerAgreement_native_iff :
    V.{u}.SatisfiesSentence powerAgreement ↔ PowerComparison.{u} := by
  rw [powerAgreement_iff zf]
  constructor
  · intro h κ big θ next H reg
    obtain ⟨p, l, sq⟩ := h _ _ _ _ ordinals.omega (ordinals.into (omega0_lt_ord.mpr big))
      (ordinals.cardinal κ) (region_native_iff.mpr ⟨next, reg⟩)
    refine ⟨sameSubsets_iff.symm.trans p, l, fun agree => ?_⟩
    obtain ⟨n, g⟩ := sq (sameSubsets_iff.mpr agree)
    exact ⟨(innerNext_iff_native _ _).mp n, (innerSystem_iff_native _ _).mp g⟩
  · intro h w a t H hw wa ca region
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial ca
    obtain ⟨θ, rfl⟩ := all_ordinals region.2.2.1
    obtain ⟨next, reg⟩ := region_native_iff.mp region
    obtain ⟨p, l, sq⟩ := h κ (omega0_lt_ord.mp (ordinals.lt.mp wa)) θ next H reg
    refine ⟨sameSubsets_iff.trans p, l, fun agree => ?_⟩
    obtain ⟨n, g⟩ := sq (sameSubsets_iff.mp agree)
    exact ⟨(innerNext_iff_native _ _).mpr n, (innerSystem_iff_native _ _).mpr g⟩

theorem localSquare_native_iff :
    V.{u}.SatisfiesSentence localSquare ↔ SquareFromAgreement.{u} := by
  rw [localSquare_iff zf]
  constructor
  · intro h κ sing agree
    obtain ⟨next, F, lf, ⟨_, S, lim, sys⟩, _⟩ :=
      h _ _ _ ordinals.omega (native_singular_iff.mpr sing) (hartogs κ) (sameSubsets_iff.mpr agree)
    exact ⟨(innerNext_iff_native _ _).mp next,
      (innerSystem_iff_native _ _).mp ⟨S, lim, F, lf, sys⟩⟩
  · intro h w a t hw sing next agree
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial sing.1
    obtain rfl := unique_hartogs next (hartogs κ)
    obtain ⟨n, sq⟩ := h κ (native_singular_iff.mp sing) (sameSubsets_iff.mp agree)
    obtain ⟨S, lim, F, lf, sys⟩ := (innerSystem_iff_native _ _).mpr sq
    have wa := dj_singular_uncountable_l zf ordinals.omega sing
    have inf : V.IsInfiniteCardinal (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val κ.ord) :=
      ⟨sing.1, ZF.exists_inclusionInjection zf (pairs zf) (sing.1.1.transitive _ wa)⟩
    exact ⟨(innerNext_iff_native _ _).mpr n, F, lf, ⟨dj_core_of_single_l zf (.inl lf), S, lim, sys⟩,
      no_thread sg_project_zfc ordinals.omega inf (hartogs_successor zf sing.1 next) lim sys⟩

theorem powerComparison : PowerComparison.{u} :=
  powerAgreement_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc powerAgreement_derives)

theorem squareFromAgreement (no : ¬ HasInnerMeasurable.{u}) : SquareFromAgreement.{u} :=
  localSquare_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) localSquare_derives)

theorem SameSubsets.square (agree : SameSubsets κ) (no : ¬ HasInnerMeasurable.{u})
    (sing : κ.IsSingular) : JensenSquare κ := by
  obtain ⟨C, _, sys⟩ := (squareFromAgreement no κ sing agree).2
  exact ⟨C, sys⟩

end InfinitaryCombinatorics.DoddJensen
