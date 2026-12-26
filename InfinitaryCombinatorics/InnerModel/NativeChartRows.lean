import InfinitaryCombinatorics.InnerModel.SmallCharts
import InfinitaryCombinatorics.InnerModel.SuccessorCharts
import InfinitaryCombinatorics.InnerModel.NativeCore

/-! # Paired chart tables in K on native ordinals

The two graph codes are retained across the equivalence. In particular
the chosen inverse at a nonzero initial segment goes with that row's
injection. The assertion that the chosen carrier is a Jensen level or
an iterable stage is interpreted in the full small graph universe.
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


namespace Chart
variable {θ α : Ordinal.{u}} {H F G : V.{u}.Domain}

def Paired (α : Ordinal.{u}) (f g : θ.ToType → V.{u}.Domain) : Prop :=
  ∀ i : θ.ToType, ∃ j : Iio i ↪ α.ToType,
    f i = (beforePoint i).mapCode (Presents.ordinal α) j ∧
    (Nonempty (Iio i) → ∃ r : α.ToType → Iio i,
      g i = (Presents.ordinal α).mapCode (beforePoint i) r ∧ Function.LeftInverse r j)

theorem region_iff :
    RegionCharts (ZF.modelsKP zf) (ordinals.val α) (ordinals.val θ) H F G ↔
    ∃ f g : θ.ToType → V.{u}.Domain, F = code f ∧ G = code g ∧
      Small H f ∧ Small H g ∧ Paired α f g := by
  constructor
  · rintro ⟨ft, gt, inj, ret⟩
    obtain ⟨f, rfl, fs⟩ := table_iff.mp ft
    obtain ⟨g, rfl, gs⟩ := table_iff.mp gt
    refine ⟨f, g, rfl, rfl, fs, gs, fun i => ?_⟩
    have fi := (entry ordinals.point f _ _).mpr ⟨i, rfl, rfl⟩
    have gi := (entry ordinals.point g _ _).mpr ⟨i, rfl, rfl⟩
    obtain ⟨j, fj⟩ := ((beforePoint i).injection_iff (Presents.ordinal α)).mp (inj _ _ fi)
    refine ⟨j, fj, ?_⟩
    rintro ⟨x⟩
    obtain ⟨fn, back⟩ := ret _ _ gi _ ((beforePoint i).point x)
    exact ((beforePoint i).leftInverse_iff (Presents.ordinal α) j).mp
      ⟨fn, fj ▸ back _ fi⟩
  · rintro ⟨f, g, rfl, rfl, fs, gs, both⟩
    refine ⟨table_iff.mpr ⟨f, rfl, fs⟩, table_iff.mpr ⟨g, rfl, gs⟩, ?_, ?_⟩
    · intro b p bp
      obtain ⟨i, rfl, rfl⟩ := (entry ordinals.point f _ _).mp bp
      obtain ⟨j, eq, _⟩ := both i
      exact ((beforePoint i).injection_iff (Presents.ordinal α)).mpr ⟨j, eq⟩
    · intro b q bq z zb
      obtain ⟨i, rfl, rfl⟩ := (entry ordinals.point g _ _).mp bq
      obtain ⟨j, eq, inv⟩ := both i
      obtain ⟨x, _⟩ := ((beforePoint i).mem _).mp zb
      obtain ⟨fn, ret⟩ := ((beforePoint i).leftInverse_iff (Presents.ordinal α) j).mpr (inv ⟨x⟩)
      refine ⟨fn, fun p bp => ?_⟩
      obtain ⟨l, il, rfl⟩ := (entry ordinals.point f _ _).mp bp
      obtain rfl := ordinals.point_inj il
      rw [eq]
      exact ret

end Chart

namespace Chart
variable {α : Ordinal.{u}} {R : V.{u}.Domain}

def relation (s : Set (α.ToType × α.ToType)) : V.{u}.Domain :=
  collect fun i : s => pair (ordinals.point i.val.1) (ordinals.point i.val.2)

theorem relation_iff :
    V.IsSetRelationOn (pairs zf) R (ordinals.val α) ↔
      ∃ s : Set (α.ToType × α.ToType), R = relation s := by
  constructor
  · rintro ⟨rel, bd⟩
    let s : Set (α.ToType × α.ToType) :=
      {p | V.PairMember (pairs zf) (ordinals.point p.1) (ordinals.point p.2) R}
    refine ⟨s, zf.1.eq_of_same_members _ _ (fun z => ?_)⟩
    constructor
    · intro m
      obtain ⟨x, y, p⟩ := rel z m
      obtain ⟨hx, hy⟩ := bd x y ⟨z, p, m⟩
      obtain ⟨i, rfl⟩ := ordinals.points hx
      obtain ⟨j, rfl⟩ := ordinals.points hy
      exact (mem_collect _ z).mpr ⟨⟨(i, j), z, p, m⟩, kpair_unique_l V zf.1 p (pair_spec _ _)⟩
    · intro m
      obtain ⟨i, rfl⟩ := (mem_collect _ z).mp m
      obtain ⟨p, ab, pr⟩ := i.property
      exact (kpair_unique_l V zf.1 ab (pair_spec _ _)) ▸ pr
  · rintro ⟨s, rfl⟩
    constructor
    · intro z m
      obtain ⟨_, rfl⟩ := (mem_collect _ z).mp m
      exact ⟨_, _, pair_spec _ _⟩
    · rintro x y ⟨z, p, m⟩
      obtain ⟨i, rfl⟩ := (mem_collect _ z).mp m
      obtain ⟨rfl, rfl⟩ := kpair_injective_l V p (pair_spec _ _)
      exact ⟨ordinals.point_mem _, ordinals.point_mem _⟩

end Chart

end InfinitaryCombinatorics.DoddJensen
