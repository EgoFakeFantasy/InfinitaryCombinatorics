import InfinitaryCombinatorics.Constructible.GraphUniverse.Families

/-! # Power sets and full function spaces in the graph universe

A presentation has exactly the members of the given object. In
particular the graph comparison recovers an arbitrary internal function
on a presented domain, including functions on the empty set.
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

namespace Presents
variable {X Y : Type u} {A B F : V.{u}.Domain} (a : Presents X A) (b : Presents Y B)

include a b in
theorem equinumerous_iff :
    V.Equinumerous (pairs zf) A B ↔ #X = #Y := by
  constructor
  · intro e
    obtain ⟨_, g⟩ := e.symm zf (pairs zf)
    obtain ⟨_, f⟩ := e
    exact le_antisymm ((a.le_iff b).mp ⟨_, f.1⟩) ((b.le_iff a).mp ⟨_, g.1⟩)
  intro e
  exact ZF.equinumerous_of_cardinalLessOrEqual zf (pairs zf)
    ((a.le_iff b).mpr e.le) ((b.le_iff a).mpr e.ge)

def mapCode (f : X → Y) : V.{u}.Domain := graph a.code (fun i => b.code (f i))

theorem mapFunction (f : X → Y) :
    V.IsSetFunctionFromTo (pairs zf) (a.mapCode b f) A B :=
  fn0_function_l (ZF.modelsKP zf)
    (Universe.function (g := fun i => b.code (f i)) a.inj a.mem (fun i => b.point (f i)))

theorem mapEntry (f : X → Y) (i : X) :
    V.PairMember (pairs zf) (a.code i) (b.code (f i)) (a.mapCode b f) :=
  (entry a.code (fun j => b.code (f j)) _ _).mpr ⟨i, rfl, rfl⟩

theorem mapCode_inj : Function.Injective (a.mapCode b) := by
  intro f g e
  funext i
  have p := a.mapEntry b f i
  rw [e] at p
  exact b.inj ((a.mapFunction b g).1.2 _ _ _ p (a.mapEntry b g i))

theorem mapCode_read {g : V.{u}.Domain} (fn : V.IsSetFunctionFromTo (pairs zf) g A B) :
    ∃ f : X → Y, g = a.mapCode b f := by
  have get (i : X) : ∃ j : Y, V.PairMember (pairs zf) (a.code i) (b.code j) g := by
    obtain ⟨z, m, r⟩ := fn.2.2 _ (a.point i)
    obtain ⟨j, rfl⟩ := (b.mem _).mp m
    exact ⟨j, r⟩
  choose f read using get
  refine ⟨f, fn.1.1.eq_of_pairMember_iff zf.1 (a.mapFunction b f).1.1 ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := (a.mem _).mp (fn.input_mem_of_pairMember h)
    rw [fn.1.2 _ _ _ h (read i)]
    exact a.mapEntry b f i
  intro h
  obtain ⟨i, rfl, rfl⟩ := (entry a.code (fun j => b.code (f j)) _ _).mp h
  exact read i

def maps (h : V.IsFunctionSpace (pairs zf) F A B) : Presents (X → Y) F where
  code := a.mapCode b
  inj := a.mapCode_inj b
  mem g := by
    rw [h g]
    exact ⟨a.mapCode_read b, by rintro ⟨f, rfl⟩; exact a.mapFunction b f⟩

/-- The presentation uses all native subsets of the given ordinal. -/
def powerset {θ : Ordinal.{u}} {P : V.{u}.Domain}
    (h : V.IsPowerSetOf P (ordinals.val θ)) : Presents (Set θ.ToType) P where
  code := subset
  inj := subset_inj
  mem x := by
    rw [h x]
    exact ⟨fun sub => ⟨_, (subset_row sub).symm⟩, by rintro ⟨S, rfl⟩; exact inOrdinal S⟩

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

end Presents

end InfinitaryCombinatorics.DoddJensen
