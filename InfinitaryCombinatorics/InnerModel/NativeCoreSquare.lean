import InfinitaryCombinatorics.InnerModel.NativeCore
import InfinitaryCombinatorics.InnerModel.SingularSquare
import InfinitaryCombinatorics.Constructible.Inheritance

/-! # Internal singular cardinals and their square sequences

Native ordinals are used even for an initial ordinal of K which has
ceased to be initial in the ambient universe. The singularity test and
the square graph must both be witnessed in K.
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


def InitialInCore (α : Ordinal.{u}) : Prop :=
  ∀ β < α, ∀ j : α.ToType ↪ β.ToType, ¬ InCore (injection j)

def SingularInCore (α : Ordinal.{u}) : Prop :=
  InitialInCore α ∧ ∃ δ < α, CofinalityInCore α δ

def SquareInCore (α θ : Ordinal.{u}) : Prop :=
  ∃ C : θ.ToType → Set θ.ToType, InCore (sequence C) ∧ ShortClubs α C

def CoreSingularSquares : Prop :=
  ∀ α θ : Ordinal.{u}, SingularInCore α → SuccessorInCore α θ → SquareInCore α θ

def SingularSquares : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → JensenSquare κ

namespace Core
abbrev Model := dj_core_model_l zf.{u} (ordinals.val Ordinal.omega0)

theorem zfCore : Model.{u}.Models ZF := dj_core_zf_l zf ordinals.omega

def val (α : Ordinal.{u}) : Model.{u}.Domain :=
  ⟨ordinals.val α, dj_core_ordinal_l zf _ (ordinals.ordinal _)⟩

theorem ordinal (α : Ordinal.{u}) : Model.IsOrdinal (val α) := by
  have im := dj_core_inner_l zf.{u} (ordinals.val Ordinal.omega0)
  exact (KP.kp_ord_image_l (ZF.modelsKP zfCore) (ZF.modelsKP zf) Subtype.val im.inj im.full
    (a := val α)).mpr (ordinals.ordinal _)

theorem all {b : Model.{u}.Domain} (ob : Model.IsOrdinal b) :
    ∃ α : Ordinal.{u}, b = val α := by
  have im := dj_core_inner_l zf.{u} (ordinals.val Ordinal.omega0)
  obtain ⟨α, eq⟩ := all_ordinals
    ((KP.kp_ord_image_l (ZF.modelsKP zfCore) (ZF.modelsKP zf) Subtype.val im.inj im.full).mp ob)
  exact ⟨α, Subtype.ext eq⟩

variable {α β θ : Ordinal.{u}}

theorem lt : Model.mem (val β) (val α) ↔ β < α := by
  change V.mem (ordinals.val β) (ordinals.val α) ↔ β < α
  exact ordinals.lt

theorem embeds_iff :
    Structure.CardinalLessOrEqual (pairs zfCore.{u}) (val α) (val β) ↔
      ∃ f : α.ToType ↪ β.ToType, InCore (injection f) := by
  have read := (Presents.ordinal α).coreSmall_iff (Presents.ordinal β)
  constructor
  · intro le
    exact (read.mp (dj_core_small_l zf ordinals.omega le)).2
  · intro h
    exact dj_small_core_l zf ordinals.omega (a := val α) (d := val β)
      (read.mpr ⟨(val α).property, h⟩)

theorem initial_iff :
    Structure.IsCardinal (pairs zfCore.{u}) (val α) ↔ InitialInCore α := by
  constructor
  · intro ca β lt' f hf
    exact ZF.cardinal_not_le_member_l (pairs zfCore.{u}) zfCore ca (lt.mpr lt') (embeds_iff.mpr ⟨f, hf⟩)
  · intro ca
    refine ⟨ordinal α, fun b ba eq => ?_⟩
    obtain ⟨β, rfl⟩ := all ((ordinal α).mem ba)
    obtain ⟨g, bij⟩ := eq.symm zfCore (pairs zfCore.{u})
    obtain ⟨j, hj⟩ := embeds_iff.mp ⟨g, bij.1⟩
    exact ca β (lt.mp ba) j hj

theorem singular_iff :
    Structure.IsSingularCardinal (pairs zfCore.{u}) (val α) ↔ SingularInCore α := by
  constructor
  · rintro ⟨ca, d, da, cf⟩
    obtain ⟨δ, rfl⟩ := all ((ordinal α).mem da)
    exact ⟨initial_iff.mp ca, δ, lt.mp da, coreCofinality_native_iff.mp
      ((coreCofinality_iff zf ordinals.omega).mpr cf)⟩
  · rintro ⟨ca, δ, da, cf⟩
    exact ⟨initial_iff.mpr ca, val δ, lt.mpr da,
      (coreCofinality_iff zf ordinals.omega (d := val δ) (a := val α)).mp
        (coreCofinality_native_iff.mpr cf)⟩

theorem successor_iff :
    Structure.IsHartogsNumber (pairs zfCore.{u}) (val θ) (val α) ↔ SuccessorInCore α θ :=
  (coreHartogs_iff zf ordinals.omega (t := val θ) (a := val α)).symm.trans coreHartogs_native_iff

theorem square_iff :
    Holds (val α) (val θ) ↔ SquareInCore α θ := by
  constructor
  · rintro ⟨S, lim, F, hs⟩
    have out := (coreSquareAt_iff zf ordinals.omega (F := F.val)
      (ordinal α) (ordinal θ)).mpr ⟨F, rfl, S, lim, hs⟩
    obtain ⟨core, T, tm, P, pow, fn, rows⟩ := out
    have g := ordinals.rows_graph tm pow fn
    obtain ⟨_, _, r⟩ := sequence_graph (ordinals.rows θ F.val)
    exact ⟨_, (g.unique r) ▸ core, g.read_clubs ⟨P, pow, fn, rows⟩⟩
  · rintro ⟨C, core, short⟩
    obtain ⟨S, _, g⟩ := sequence_graph C
    obtain ⟨F, _, T, lim, sys⟩ := (coreSquareAt_iff zf ordinals.omega (F := sequence C)
      (ordinal α) (ordinal θ)).mp ⟨core, S, g.limits, g.write_clubs short⟩
    exact ⟨T, lim, F, sys⟩

end Core

theorem inK_singularSquares_iff :
    V.{u}.SatisfiesSentence (inK singularSquares) ↔ CoreSingularSquares.{u} := by
  rw [inK_iff zf ordinals.omega, singularSquares_iff Core.zfCore]
  constructor
  · intro h α θ sing next
    exact Core.square_iff.mp (h _ _ (Core.singular_iff.mpr sing) (Core.successor_iff.mpr next))
  · intro h a t sing next
    obtain ⟨α, rfl⟩ := Core.all sing.1.1
    obtain ⟨θ, rfl⟩ := Core.all next.1
    exact Core.square_iff.mpr (h _ _ (Core.singular_iff.mp sing) (Core.successor_iff.mp next))

theorem native_singular_iff {κ : Cardinal.{u}} :
    V.IsSingularCardinal (pairs zf) (ordinals.val κ.ord) ↔ κ.IsSingular := by
  constructor
  · intro h
    have big := dj_singular_uncountable_l zf ordinals.omega h
    obtain ⟨_, v, lt, cf⟩ := h
    obtain rfl := cofinality_read cf
    exact ⟨(omega0_lt_ord.mp (ordinals.lt.mp big)).le, (ord_lt_ord.mp (ordinals.lt.mp lt)).ne⟩
  · intro h
    have lim := ordinalLimit_iff.mpr (isSuccLimit_ord h.aleph0_le)
    exact ⟨ordinals.cardinal κ, _, ordinals.into (ord_lt_ord.mpr h.cof_ord_lt),
      (cofinality_iff lim).mpr rfl⟩

theorem singularSquares_native_iff :
    V.{u}.SatisfiesSentence singularSquares ↔ SingularSquares.{u} := by
  rw [singularSquares_iff zf]
  constructor
  · intro h κ sing
    exact (Universe.jensenSquare_iff κ).mpr (h _ _ (native_singular_iff.mpr sing) (hartogs κ))
  · intro h a t sing next
    obtain ⟨κ, rfl⟩ := initial sing.1
    rw [unique_hartogs next (hartogs κ)]
    exact (Universe.jensenSquare_iff κ).mp (h κ (native_singular_iff.mp sing))

theorem singularSquares_transfer (no : ¬ HasInnerMeasurable.{u})
    (internal : CoreSingularSquares.{u}) : SingularSquares.{u} :=
  singularSquares_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l (nativeModels no) singularSquares_transfer_derives)
    (inK_singularSquares_iff.mpr internal))

end InfinitaryCombinatorics.DoddJensen
