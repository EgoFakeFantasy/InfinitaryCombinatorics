import InfinitaryCombinatorics.InnerModel.CoreCofinality
import InfinitaryCombinatorics.InnerModel.SmallCofinality
import InfinitaryCombinatorics.InnerModel.SmallPowers

/-! # Cofinal sets and injections with their graphs in K

All indices, including the ordinals in the minimum defining cofinality,
stay in the original universe. Membership in K is tested on the actual
set graph. An injection in V alone would give a different minimum.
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

/-- The Dodd–Jensen class in the full small graph universe. -/
def InCore (x : V.{u}.Domain) : Prop :=
  Dj_core_d (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) x

namespace Presents
variable {X Y : Type u} {A B : V.{u}.Domain} (a : Presents X A) (b : Presents Y B)

include a b in
theorem injection_iff {f : V.{u}.Domain} :
    V.IsSetInjectionFromTo (pairs zf) f A B ↔ ∃ j : X ↪ Y, f = a.mapCode b j := by
  constructor
  · rintro ⟨fn, inj⟩
    obtain ⟨j, rfl⟩ := a.mapCode_read b fn
    refine ⟨⟨j, ?_⟩, rfl⟩
    intro x y eq
    exact a.inj (inj _ _ _ (a.mapEntry b j x) (eq.symm ▸ a.mapEntry b j y))
  · rintro ⟨j, rfl⟩
    refine ⟨a.mapFunction b j, ?_⟩
    intro x y z xz yz
    obtain ⟨i, rfl, rfl⟩ := (entry a.code (fun i => b.code (j i)) _ _).mp xz
    obtain ⟨k, rfl, h⟩ := (entry a.code (fun i => b.code (j i)) _ _).mp yz
    exact congrArg a.code (j.injective (b.inj h))

/-- An embedding whose source and graph both belong to K. -/
def EmbedsInCore : Prop := InCore A ∧ ∃ f : X ↪ Y, InCore (a.mapCode b f)

theorem coreSmall_iff :
    Dj_small_d (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) B A ↔ a.EmbedsInCore b := by
  constructor
  · rintro ⟨ha, F, hF, inj⟩
    obtain ⟨f, rfl⟩ := (a.injection_iff b).mp inj
    exact ⟨ha, f, hF⟩
  · rintro ⟨ha, f, hf⟩
    exact ⟨ha, _, hf, (a.injection_iff b).mpr ⟨f, rfl⟩⟩

end Presents

variable {α β δ : Ordinal.{u}}

theorem ordinalLimit_iff :
    V.IsLimitOrdinal (ordinals.val α) ↔ Order.IsSuccLimit α := by
  constructor
  · rintro ⟨_, ⟨z, za⟩, up⟩
    obtain ⟨β, lt, _⟩ := (ordinals.members _ _).mp za
    refine Order.isSuccLimit_iff_of_orderBot.mpr ⟨(bot_le.trans_lt lt).ne', ?_⟩
    apply Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo.mpr
    intro ξ h
    obtain ⟨y, ya, xy⟩ := up _ (ordinals.into h)
    obtain ⟨η, ylt, rfl⟩ := (ordinals.members _ _).mp ya
    exact ⟨η, ordinals.lt.mp xy, ylt⟩
  · intro h
    refine ⟨ordinals.ordinal _, ⟨_, ordinals.into h.bot_lt⟩, fun z za => ?_⟩
    obtain ⟨ξ, lt, rfl⟩ := (ordinals.members _ _).mp za
    obtain ⟨η, xy, ya⟩ := h.lt_iff_nonempty_Ioo.mp lt
    exact ⟨_, ordinals.into ya, ordinals.into xy⟩

/-- The small cofinal supports actually available in K. -/
def CoreSupport (α β : Ordinal.{u}) : Prop :=
  ∃ S : Set α.ToType, IsCofinal S ∧
    (setPresentation S).EmbedsInCore (Presents.ordinal β)

/-- A minimum over native ordinals. Both witnesses in CoreSupport are
required to be in K even when the ambient cofinality is smaller. -/
def CofinalityInCore (α δ : Ordinal.{u}) : Prop :=
  Order.IsSuccLimit α ∧ IsLeast {β | CoreSupport α β} δ

def SuccessorInCore (α θ : Ordinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, β < θ ↔ ∃ f : β.ToType ↪ α.ToType, InCore (injection f)

theorem coreSupport_iff (lim : Order.IsSuccLimit α) :
    CoreShort (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val β)
      (ordinals.val α) ↔ CoreSupport α β := by
  constructor
  · rintro ⟨Y, co, small⟩
    let S := ordinals.row α Y
    have eq : subset S = Y := subset_row co.2.1
    refine ⟨S, ?_, ((setPresentation S).coreSmall_iff (Presents.ordinal β)).mp (eq ▸ small)⟩
    intro x
    obtain ⟨y, hy, xy⟩ := (co.2.2 _).mp (ordinals.point_mem x)
    obtain ⟨t, rfl⟩ := ordinals.points (co.2.1 y hy)
    exact ⟨t, hy, (ordinals.point_lt.mp xy).le⟩
  · rintro ⟨S, co, small⟩
    exact ⟨subset S, cofinalSubset (ordinalLimit_iff.mpr lim) co,
      ((setPresentation S).coreSmall_iff (Presents.ordinal β)).mpr small⟩

theorem coreCofinality_native_iff :
    CoreCofinality (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val δ)
      (ordinals.val α) ↔ CofinalityInCore α δ := by
  constructor
  · rintro ⟨_, short, least⟩
    have lim : Order.IsSuccLimit α := ordinalLimit_iff.mp (short.elim fun _ co => co.1.1)
    refine ⟨lim, (coreSupport_iff lim).mp short, ?_⟩
    exact fun β h => le_of_not_gt fun lt =>
      least _ (ordinals.into lt) ((coreSupport_iff lim).mpr h)
  · rintro ⟨lim, sm, least⟩
    refine ⟨ordinals.ordinal _, (coreSupport_iff lim).mpr sm, fun b bd h => ?_⟩
    obtain ⟨β, lt, rfl⟩ := (ordinals.members _ _).mp bd
    exact lt.not_ge (least ((coreSupport_iff lim).mp h))

theorem coreHartogs_native_iff :
    CoreHartogs (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val δ)
      (ordinals.val α) ↔ SuccessorInCore α δ := by
  have small (β : Ordinal.{u}) :
      Dj_small_d (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val α)
        (ordinals.val β) ↔ ∃ f : β.ToType ↪ α.ToType, InCore (injection f) := by
    rw [(Presents.ordinal β).coreSmall_iff (Presents.ordinal α)]
    exact ⟨fun h => h.2, fun h => ⟨dj_core_ordinal_l zf _ (ordinals.ordinal _), h⟩⟩
  constructor
  · intro h β
    exact ordinals.lt.symm.trans ((h.2 _ (ordinals.ordinal β)).trans (small β))
  · intro h
    refine ⟨ordinals.ordinal _, fun b ob => ?_⟩
    obtain ⟨β, rfl⟩ := all_ordinals ob
    exact ordinals.lt.trans ((h β).trans (small β).symm)

end InfinitaryCombinatorics.DoddJensen
