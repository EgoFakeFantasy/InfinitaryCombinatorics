import InfinitaryCombinatorics.Constructible.NativeStatement

/-! # Small presentations of sets and families in the full graph universe

The ambient graph universe itself lives one level up. The indices of
a presented set, subsets of an ordinal, and families of such subsets
all live in Type u. Compare injections on those indices, never the
cardinal of the entire domain of the model.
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

/-- A presentation of all members, without repetitions. -/
structure Presents (X : Type u) (A : V.{u}.Domain) where
  code : X → V.{u}.Domain
  inj : Function.Injective code
  mem : ∀ z, V.mem z A ↔ ∃ i, z = code i

namespace Presents
variable {X Y : Type u} {A B : V.{u}.Domain} (a : Presents X A) (b : Presents Y B)

theorem point (i : X) : V.mem (a.code i) A := (a.mem _).mpr ⟨i, rfl⟩

include a b in
/-- Both directions use actual graph entries. No choice of a representative
of a subset is needed after its members have been read. -/
theorem le_iff :
    V.CardinalLessOrEqual (pairs zf) A B ↔ #X ≤ #Y := by
  constructor
  · rintro ⟨F, fn, inj⟩
    have get (i : X) : ∃ j : Y, Rd_entry_d (a.code i) (b.code j) F := by
      obtain ⟨z, m, r⟩ := fn.2.2 _ (a.point i)
      obtain ⟨j, rfl⟩ := (b.mem _).mp m
      exact ⟨j, r⟩
    choose f r using get
    refine ⟨⟨f, ?_⟩⟩
    intro i j e
    exact a.inj (inj _ _ _ (r i) (e.symm ▸ r j))
  · rintro ⟨f⟩
    let g := fun i => b.code (f i)
    have fn := Universe.function (g := g) a.inj a.mem (fun i => b.point (f i))
    refine ⟨_, fn0_function_l (ZF.modelsKP zf) fn, ?_⟩
    intro x y z xz yz
    obtain ⟨i, rfl, rfl⟩ := (entry a.code g _ _).mp xz
    obtain ⟨j, rfl, h⟩ := (entry a.code g _ _).mp yz
    exact congrArg a.code (f.injective (b.inj h))

def ordinal (θ : Ordinal.{u}) : Presents θ.ToType (ordinals.val θ) where
  code := ordinals.point
  inj := ordinals.point_inj
  mem _ := ⟨ordinals.points, by rintro ⟨i, rfl⟩; exact ordinals.point_mem _⟩

include a in
theorem bound_iff (κ : Cardinal.{u}) :
    V.CardinalLessOrEqual (pairs zf) A (ordinals.val κ.ord) ↔ #X ≤ κ := by
  rw [a.le_iff (ordinal _), mk_ord_toType]

end Presents

variable {θ : Ordinal.{u}} {A B : Set θ.ToType}

def setPresentation (A : Set θ.ToType) : Presents A (subset A) where
  code i := ordinals.point i.val
  inj _ _ h := Subtype.ext (ordinals.point_inj h)
  mem := mem_collect _

theorem inOrdinal (A : Set θ.ToType) :
    V.MemberSubset (subset A) (ordinals.val θ) := by
  intro z h
  obtain ⟨i, _, rfl⟩ := (mem_subset _ _).mp h
  exact ordinals.point_mem i

theorem inclusion_iff :
    V.MemberSubset (subset A) (subset B) ↔ A ⊆ B := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, e⟩ := (mem_subset B _).mp
      (h _ ((mem_subset A _).mpr ⟨i, hi, rfl⟩))
    exact (ordinals.point_inj e).symm ▸ hj
  intro h z m
  obtain ⟨i, hi, rfl⟩ := (mem_subset A _).mp m
  exact (mem_subset B _).mpr ⟨i, h hi, rfl⟩

/-- Every internal subset of the represented ordinal is recovered. -/
theorem subset_row {x : V.{u}.Domain} (h : V.MemberSubset x (ordinals.val θ)) :
    subset (ordinals.row θ x) = x := by
  apply zf.1.eq_of_same_members
  intro z
  rw [mem_subset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro m
    obtain ⟨i, rfl⟩ := ordinals.points (h z m)
    exact ⟨i, m, rfl⟩

theorem subset_inj : Function.Injective (subset (θ := θ)) :=
  Function.LeftInverse.injective (f := subset) (g := ordinals.row θ) row_subset

def family (P : Set (Set θ.ToType)) : V.{u}.Domain :=
  collect fun i : P => subset i.val

def familyPresentation (P : Set (Set θ.ToType)) : Presents P (family P) where
  code i := subset i.val
  inj _ _ h := Subtype.ext (subset_inj h)
  mem := mem_collect _

theorem mem_family (P : Set (Set θ.ToType)) (x : V.{u}.Domain) :
    V.mem x (family P) ↔ ∃ Y ∈ P, x = subset Y := by
  refine ((familyPresentation P).mem x).trans ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  rintro ⟨Y, h, rfl⟩
  exact ⟨⟨Y, h⟩, rfl⟩

/-- Exact family readback, in particular for arbitrary internally chosen
families. The members may have different cardinalities. -/
theorem family_read {F : V.{u}.Domain}
    (h : ∀ x, V.mem x F → V.MemberSubset x (ordinals.val θ)) :
    family {Y : Set θ.ToType | V.mem (subset Y) F} = F := by
  apply zf.1.eq_of_same_members
  intro x
  rw [mem_family]
  constructor
  · rintro ⟨Y, m, rfl⟩
    exact m
  · intro m
    have e := subset_row (h x m)
    exact ⟨ordinals.row θ x, show V.mem (subset (ordinals.row θ x)) F from e.symm ▸ m, e.symm⟩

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

end InfinitaryCombinatorics.DoddJensen
