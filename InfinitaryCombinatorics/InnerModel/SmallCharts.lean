import InfinitaryCombinatorics.InnerModel.CoreGraphs
import InfinitaryCombinatorics.InnerModel.RegionCharts

/-! # Native charts on the initial segments of an ordinal

The two ordinal types and every initial segment are in the original
universe. Table and prefix membership always concern the actual graphs.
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


variable {θ α : Ordinal.{u}}

def beforePoint (i : θ.ToType) : Presents (Iio i) (ordinals.point i) where
  code x := ordinals.point x.val
  inj _ _ e := Subtype.ext (ordinals.point_inj e)
  mem _ := by
    constructor
    · intro m
      obtain ⟨j, lt, rfl⟩ := ordinals.below m
      exact ⟨⟨j, lt⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ordinals.point_lt.mpr j.property

namespace Presents
variable {X Y : Type u} {A B g : V.{u}.Domain} (a : Presents X A) (b : Presents Y B)
include a b

theorem leftInverse_iff (j : X ↪ Y) :
    (V.IsSetFunctionFromTo (pairs zf) g B A ∧
      ∀ x y, V.PairMember (pairs zf) x y (a.mapCode b j) → V.PairMember (pairs zf) y x g) ↔
    ∃ r : Y → X, g = b.mapCode a r ∧ Function.LeftInverse r j := by
  constructor
  · rintro ⟨gf, back⟩
    obtain ⟨r, rfl⟩ := b.mapCode_read a gf
    refine ⟨r, rfl, fun x => ?_⟩
    exact a.inj (gf.1.2 _ _ _ (b.mapEntry a r (j x)) (back _ _ (a.mapEntry b j x)))
  · rintro ⟨r, rfl, back⟩
    refine ⟨b.mapFunction a r, fun x y xy => ?_⟩
    obtain ⟨i, rfl, rfl⟩ := (entry a.code (fun i => b.code (j i)) _ _).mp xy
    have h := b.mapEntry a r (j i)
    rw [back i] at h
    exact h

end Presents

namespace Chart

def code (f : θ.ToType → V.{u}.Domain) := graph ordinals.point f

def prefixCode (f : θ.ToType → V.{u}.Domain) (i : θ.ToType) :=
  graph (beforePoint i).code (fun x => f x.val)

def Small (H : V.{u}.Domain) (f : θ.ToType → V.{u}.Domain) : Prop :=
  ∀ i, V.mem (f i) H ∧ V.mem (prefixCode f i) H

theorem prefix_isRestriction (f : θ.ToType → V.{u}.Domain) (i : θ.ToType) :
    V.IsRestrictionOf (pairs zf) (prefixCode f i) (code f) (ordinals.point i) := by
  refine ⟨?_, fun x y => ?_⟩
  · intro z m
    obtain ⟨j, rfl⟩ := (mem_collect _ _).mp m
    exact ⟨_, _, pair_spec _ _⟩
  rw [show V.PairMember (pairs zf) x y (prefixCode f i) ↔ _ from
    entry (beforePoint i).code (fun j => f j.val) x y]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨(beforePoint i).point j, (entry ordinals.point f _ _).mpr ⟨j.val, rfl, rfl⟩⟩
  · rintro ⟨lt, edge⟩
    obtain ⟨j, rfl, rfl⟩ := (entry ordinals.point f _ _).mp edge
    exact ⟨⟨j, ordinals.point_lt.mp lt⟩, rfl, rfl⟩

variable {H F : V.{u}.Domain}

theorem table_iff :
    ChartTable (ZF.modelsKP zf) (ordinals.val θ) H F ↔
      ∃ f : θ.ToType → V.{u}.Domain, F = code f ∧ Small H f := by
  constructor
  · rintro ⟨fn, cut⟩
    choose f fh read using fun i : θ.ToType => fn.2.2 _ (ordinals.point_mem i)
    have gf := fn0_function_l (ZF.modelsKP zf)
      (Universe.function (g := f) ordinals.point_inj (Presents.ordinal θ).mem fh)
    have eq : F = code f := by
      apply fn.1.1.eq_of_pairMember_iff zf.1 gf.1.1
      intro x y
      constructor
      · intro h
        obtain ⟨i, rfl⟩ := ordinals.points (fn.input_mem_of_pairMember h)
        rw [fn.1.2 _ _ _ h (read i)]
        exact (entry ordinals.point f _ _).mpr ⟨i, rfl, rfl⟩
      · intro h
        obtain ⟨i, rfl, rfl⟩ := (entry ordinals.point f _ _).mp h
        exact read i
    subst F
    refine ⟨f, rfl, fun i => ⟨fh i, ?_⟩⟩
    obtain ⟨P, ph, restrict⟩ := cut _ (ordinals.point_mem i)
    have hp := prefix_isRestriction f i
    have eq := restrict.1.eq_of_pairMember_iff zf.1 hp.1
      (fun x y => (restrict.2 x y).trans (hp.2 x y).symm)
    exact eq ▸ ph
  · rintro ⟨f, rfl, h⟩
    refine ⟨fn0_function_l (ZF.modelsKP zf)
      (Universe.function (g := f) ordinals.point_inj (Presents.ordinal θ).mem (fun i => (h i).1)), ?_⟩
    intro b bt
    obtain ⟨i, rfl⟩ := ordinals.points bt
    exact ⟨_, (h i).2, prefix_isRestriction f i⟩

end Chart

end InfinitaryCombinatorics.DoddJensen
