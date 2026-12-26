import InfinitaryCombinatorics.InnerModel.SquareObstruction
import InfinitaryCombinatorics.InnerModel.NativeAgreement
import InfinitaryCombinatorics.InnerModel.NativeCapture

/-! # Collapse at the L-successor, with the actual chart rows

The embedding and its retraction occur at the same point of the two
core-model tables. Neither graph belongs to L. All three cardinal
comparisons refer to the specified universes.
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


variable {κ : Cardinal.{u}} {θ : Ordinal.{u}}

def Chart.Collapse (κ : Cardinal.{u}) {θ : Ordinal.{u}} (f g : θ.ToType → V.{u}.Domain) : Prop :=
  ∃ (δ : Ordinal.{u}) (i : θ.ToType), κ.ord < δ ∧ δ < θ ∧ ordinals.point i = ordinals.val δ ∧
    SuccessorInL κ.ord δ ∧ SquareInL κ.ord δ ∧ δ.card = κ ∧
    ∃ (j : δ.ToType ↪ κ.ord.ToType) (r : κ.ord.ToType → δ.ToType),
      f i = injection j ∧ g i = (Presents.ordinal κ.ord).mapCode (Presents.ordinal δ) r ∧
      ¬ L_d (f i) ∧ ¬ L_d (g i) ∧ Function.LeftInverse r j

def SquareDrop (κ : Cardinal.{u}) (θ : Ordinal.{u}) : Prop :=
  ∃ H f g, Chart.Tables κ θ H f g ∧
    (∃ A : Set κ.ord.ToType, V.mem (subset A) H ∧ ¬ L_d (M := V) (subset A)) ∧
    Chart.Collapse κ f g ∧ CofinalCapture.{u}

theorem dropWitness_iff :
    DropWitness (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val κ.ord)
      (ordinals.val θ) ↔ SquareDrop κ θ := by
  constructor
  · rintro ⟨H, F, G, charts, ⟨X, xh, sub, nl⟩,
      ⟨b, bt, ab, next, sys, size, u, _, v, _, bf, bg, nu, nv, inj, fn, _, back⟩, cap⟩
    obtain ⟨f, g, rfl, rfl, tables⟩ := localCharts_native_iff.mp charts
    refine ⟨H, f, g, tables, ⟨ordinals.row κ.ord X, ?_⟩, ?_, cofinalCapture_iff.mp cap⟩
    · rw [subset_row sub]
      exact ⟨xh, nl⟩
    obtain ⟨δ, lt, rfl⟩ := (ordinals.members _ _).mp bt
    obtain ⟨i, eq, rfl⟩ := (entry ordinals.point f _ _).mp bf
    obtain ⟨k, eq', rfl⟩ := (entry ordinals.point g _ _).mp bg
    have ik := ordinals.point_inj (eq.symm.trans eq')
    subst k
    refine ⟨δ, i, ordinals.lt.mp ab, lt, eq.symm, (innerNext_iff_native _ _).mp next,
      (innerSystem_iff_native _ _).mp sys, ?_, ?_⟩
    · simpa only [card_ord] using (size_iff _ _).mp size
    obtain ⟨j, eqj⟩ := ((Presents.ordinal δ).injection_iff (Presents.ordinal κ.ord)).mp inj
    rw [eqj] at back
    obtain ⟨r, eqr, ret⟩ :=
      ((Presents.ordinal δ).leftInverse_iff (Presents.ordinal κ.ord) j).mp ⟨fn, back⟩
    exact ⟨j, r, eqj, eqr, nu, nv, ret⟩
  · rintro ⟨H, f, g, tables, ⟨A, ah, nl⟩,
      ⟨δ, i, lt, dt, eq, next, sys, size, j, r, eqj, eqr, nf, ng, ret⟩, cap⟩
    have inj := ((Presents.ordinal δ).injection_iff (Presents.ordinal κ.ord)).mpr ⟨j, eqj⟩
    obtain ⟨fn, back⟩ :=
      ((Presents.ordinal δ).leftInverse_iff (Presents.ordinal κ.ord) j).mpr ⟨r, eqr, ret⟩
    change f i = (Presents.ordinal δ).mapCode (Presents.ordinal κ.ord) j at eqj
    rw [← eqj] at back
    obtain ⟨sm, sn, _⟩ := tables.2.2.2.2.2.2
    refine ⟨H, _, _, localCharts_native_iff.mpr ⟨f, g, rfl, rfl, tables⟩,
      ⟨_, ah, inOrdinal A, nl⟩, ?_, cofinalCapture_iff.mpr cap⟩
    refine ⟨_, ordinals.into dt, ordinals.into lt, (innerNext_iff_native _ _).mpr next,
      (innerSystem_iff_native _ _).mpr sys, (size_iff _ _).mpr (by rw [size, card_ord]),
      _, (sm i).1, _, (sn i).1, (entry ordinals.point f _ _).mpr ⟨i, eq.symm, rfl⟩,
      (entry ordinals.point g _ _).mpr ⟨i, eq.symm, rfl⟩, nf, ng, inj, fn, ?_, back⟩
    intro x xb
    obtain ⟨y, ya, xy⟩ := inj.1.2.2 x xb
    exact ⟨y, ya, back _ _ xy⟩

def SingularDrops : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → ¬ JensenSquare κ → SquareDrop κ (Order.succ κ).ord

theorem squareFailure_native_iff :
    V.{u}.SatisfiesSentence squareFailure ↔ SingularDrops.{u} := by
  rw [squareFailure_iff zf]
  constructor
  · intro h κ sing fail
    exact dropWitness_iff.mp (h _ _ _ ordinals.omega (native_singular_iff.mpr sing)
      (hartogs κ) (fun sq => fail ((Universe.jensenSquare_iff κ).mpr sq)))
  · intro h w a t hw sing next fail
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial sing.1
    obtain rfl := unique_hartogs next (hartogs κ)
    exact dropWitness_iff.mpr (h κ (native_singular_iff.mp sing)
      (fun sq => fail ((Universe.jensenSquare_iff κ).mp sq)))

theorem singularSquareDrop (no : ¬ HasInnerMeasurable.{u}) : SingularDrops.{u} :=
  squareFailure_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) squareFailure_derives)

theorem newSubset_of_failure (no : ¬ HasInnerMeasurable.{u}) (sing : κ.IsSingular)
    (fail : ¬ JensenSquare κ) :
    ∃ A : Set κ.ord.ToType, InCore (subset A) ∧ ¬ L_d (M := V) (subset A) := by
  obtain ⟨_, _, _, tables, ⟨A, ah, nl⟩, _⟩ := singularSquareDrop no κ sing fail
  exact ⟨A, Dj_core_d.transitive_l zf tables.2.1 ah, nl⟩

end InfinitaryCombinatorics.DoddJensen
