import InfinitaryCombinatorics.InnerModel.NativeChartRows
import InfinitaryCombinatorics.InnerModel.Presentations

/-! # The joint successor-region theorem in the graph universe

All size witnesses, the generating relation in the bounded case and
both enumeration tables use the original set codes. Iterability is
that of the indicated stage in the full graph universe.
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


variable {κ : Cardinal.{u}} {θ : Ordinal.{u}} {H : V.{u}.Domain}

def HereditarilyInCore (θ : Ordinal.{u}) (x : V.{u}.Domain) : Prop :=
  ∃ (T : V.{u}.Domain) (X : Type u) (e : Presents X T) (β : Ordinal.{u}),
    β < θ ∧ V.TransitiveSet T ∧ V.mem x T ∧ e.EmbedsInCore (Presents.ordinal β)

def PresentedRegion (α θ : Ordinal.{u}) (H : V.{u}.Domain) : Prop :=
  (∃ s : Set (α.ToType × α.ToType), InCore (Chart.relation s) ∧
    Ja_value_d (M := V) (Chart.relation s) (ordinals.val θ) H) ∨
  ∃ Y U, InCore Y ∧ InCore U ∧ Dj_iterable_d (ZF.modelsKP zf) (ordinals.val θ) Y U ∧
    V.MemberSubset H Y

def Chart.Tables (κ : Cardinal.{u}) (θ : Ordinal.{u}) (H : V.{u}.Domain)
    (f g : θ.ToType → V.{u}.Domain) : Prop :=
  SuccessorInCore κ.ord θ ∧ InCore H ∧
    (∀ x, V.mem x H ↔ HereditarilyInCore θ x) ∧ PresentedRegion κ.ord θ H ∧
    InCore (Chart.code f) ∧ InCore (Chart.code g) ∧
    Chart.Small H f ∧ Chart.Small H g ∧ Chart.Paired κ.ord f g

def ChartSystem (κ : Cardinal.{u}) (θ : Ordinal.{u}) : Prop :=
  ∃ H f g, Chart.Tables κ θ H f g

theorem hereditary_iff (x : V.{u}.Domain) :
    Dj_hered_d (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val θ) x ↔
      HereditarilyInCore θ x := by
  constructor
  · rintro ⟨T, i, it, tr, xt, sm⟩
    obtain ⟨β, lt, rfl⟩ := (ordinals.members _ _).mp it
    obtain ⟨X, ⟨e⟩⟩ := Presents.exists_index T
    exact ⟨T, X, e, β, lt, tr, xt, (e.coreSmall_iff (Presents.ordinal β)).mp sm⟩
  · rintro ⟨T, X, e, β, lt, tr, xt, sm⟩
    exact ⟨T, _, ordinals.into lt, tr, xt, (e.coreSmall_iff (Presents.ordinal β)).mpr sm⟩

theorem presentedRegion_iff {α : Ordinal.{u}} :
    CoreAlternatives (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val α) (ordinals.val θ) H ↔ PresentedRegion α θ H := by
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨R, rel, core, stage⟩
    obtain ⟨s, rfl⟩ := Chart.relation_iff.mp rel
    exact ⟨s, core, stage⟩
  · rintro ⟨s, core, stage⟩
    exact ⟨_, Chart.relation_iff.mpr ⟨s, rfl⟩, core, stage⟩

theorem region_native_iff :
    Dj_successor_region_d (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val κ.ord) (ordinals.val θ) H ↔
      SuccessorInCore κ.ord θ ∧ ∀ x, V.mem x H ↔ HereditarilyInCore θ x := by
  constructor
  · rintro ⟨_, _, o, next, region⟩
    exact ⟨coreHartogs_native_iff.mp ⟨o, next⟩, fun x => (region x).trans (hereditary_iff x)⟩
  · rintro ⟨next, region⟩
    obtain ⟨ord, test⟩ := coreHartogs_native_iff.mpr next
    refine ⟨ordinals.ordinal _, ?_, ord, test, fun x => (region x).trans (hereditary_iff x).symm⟩
    rintro i ik ⟨_, m, _, inj⟩
    exact ZF.cardinal_not_le_member_l (pairs zf) zf (ordinals.cardinal κ) ik ⟨m, inj⟩

theorem localCharts_native_iff {F G : V.{u}.Domain} :
    LocalCharts (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val κ.ord) (ordinals.val θ) H F G ↔
      ∃ f g : θ.ToType → V.{u}.Domain, F = Chart.code f ∧ G = Chart.code g ∧ Chart.Tables κ θ H f g := by
  constructor
  · rintro ⟨reg, ch, alt, cf, cg, charts⟩
    obtain ⟨f, g, rfl, rfl, smallF, smallG, paired⟩ := Chart.region_iff.mp charts
    obtain ⟨next, hr⟩ := region_native_iff.mp reg
    exact ⟨f, g, rfl, rfl, next, ch, hr, presentedRegion_iff.mp alt, cf, cg, smallF, smallG, paired⟩
  · rintro ⟨f, g, rfl, rfl, next, ch, hr, alt, cf, cg, smallF, smallG, paired⟩
    exact ⟨region_native_iff.mpr ⟨next, hr⟩, ch, presentedRegion_iff.mpr alt, cf, cg,
      Chart.region_iff.mpr ⟨f, g, rfl, rfl, smallF, smallG, paired⟩⟩

theorem chartSystem_iff :
    (∃ H F G, LocalCharts (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val κ.ord) (ordinals.val θ) H F G) ↔ ChartSystem κ θ := by
  constructor
  · rintro ⟨H, F, G, charts⟩
    obtain ⟨f, g, _, _, tables⟩ := localCharts_native_iff.mp charts
    exact ⟨H, f, g, tables⟩
  · rintro ⟨H, f, g, tables⟩
    exact ⟨H, _, _, localCharts_native_iff.mpr ⟨f, g, rfl, rfl, tables⟩⟩

def SingularChartSystems : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → ChartSystem κ (Order.succ κ).ord

theorem successorCharts_native_iff :
    V.{u}.SatisfiesSentence successorCharts ↔ SingularChartSystems.{u} := by
  rw [successorCharts_iff zf]
  constructor
  · intro h κ sing
    have lim := ordinalLimit_iff.mpr (isSuccLimit_ord sing.aleph0_le)
    exact chartSystem_iff.mp (h _ _ _ _ ordinals.omega (ordinals.cardinal κ)
      ((cofinality_iff lim).mpr rfl) (ordinals.into (ord_lt_ord.mpr sing.cof_ord_lt)) (hartogs κ))
  · intro h w a v t hw ca cf va ht
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ, rfl⟩ := initial ca
    obtain rfl := cofinality_read cf
    have big := dj_singular_uncountable_l zf ordinals.omega
      (show V.IsSingularCardinal (pairs zf) (ordinals.val κ.ord) from ⟨ca, _, va, cf⟩)
    have sing : κ.IsSingular :=
      ⟨(omega0_lt_ord.mp (ordinals.lt.mp big)).le, (ord_lt_ord.mp (ordinals.lt.mp va)).ne⟩
    rw [unique_hartogs ht (hartogs κ)]
    exact chartSystem_iff.mpr (h κ sing)

theorem successorCharts_from_derivation (no : ¬ HasInnerMeasurable.{u}) :
    SingularChartSystems.{u} :=
  successorCharts_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) successorCharts_derives)

end InfinitaryCombinatorics.DoddJensen
