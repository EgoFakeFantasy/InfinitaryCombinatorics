import InfinitaryCombinatorics.InnerModel.SmallPowers

/-! # Subsets of a presented set

The inverse image reads arbitrary internal subsets, including families
of reals and families of lists. The index type is always the original
one, even when its elements are themselves sets or functions.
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
variable {X Y : Type u} {A B U P : V.{u}.Domain} (a : Presents X A) (b : Presents Y B)

def ofSet (S : Set X) : V.{u}.Domain := collect fun x : S => a.code x.val

def elements (S : Set X) : Presents S (a.ofSet S) where
  code i := a.code i.val
  inj _ _ e := Subtype.ext (a.inj e)
  mem := mem_collect _

theorem inSet (S : Set X) (x : V.{u}.Domain) :
    V.mem x (a.ofSet S) ↔ ∃ i ∈ S, x = a.code i := by
  refine ((a.elements S).mem x).trans ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  rintro ⟨i, m, rfl⟩
  exact ⟨⟨i, m⟩, rfl⟩

theorem belongs (S : Set X) (i : X) : V.mem (a.code i) (a.ofSet S) ↔ i ∈ S := by
  rw [a.inSet]
  exact ⟨fun ⟨j, m, e⟩ => (a.inj e).symm ▸ m, fun m => ⟨i, m, rfl⟩⟩

theorem contained (S : Set X) : V.MemberSubset (a.ofSet S) A := by
  intro x m
  obtain ⟨i, _, rfl⟩ := (a.inSet S x).mp m
  exact a.point i

theorem readSet (sub : V.MemberSubset U A) : ∃ S, U = a.ofSet S := by
  refine ⟨{i | V.mem (a.code i) U}, zf.1.eq_of_same_members _ _ ?_⟩
  intro x
  rw [a.inSet]
  constructor
  · intro xu
    obtain ⟨i, rfl⟩ := (a.mem _).mp (sub x xu)
    exact ⟨i, xu, rfl⟩
  rintro ⟨i, m, rfl⟩
  exact m

def subsets (pow : V.IsPowerSetOf P A) : Presents (Set X) P where
  code := a.ofSet
  inj := by
    intro S T e
    ext i
    rw [← a.belongs S, ← a.belongs T, e]
  mem x := by
    rw [pow x]
    exact ⟨a.readSet, by rintro ⟨S, rfl⟩; exact a.contained S⟩

theorem readEntry {f : X → Y} {x y : V.{u}.Domain} :
    V.PairMember (pairs zf) x y (a.mapCode b f) ↔ ∃ i, x = a.code i ∧ y = b.code (f i) :=
  entry a.code (fun i => b.code (f i)) x y

theorem value {f : X → Y} {i : X} {y : V.{u}.Domain}
    (e : V.PairMember (pairs zf) (a.code i) y (a.mapCode b f)) : y = b.code (f i) :=
  (a.mapFunction b f).1.2 _ _ _ e (a.mapEntry b f i)

end Presents

abbrev naturals := ordinals.val Ordinal.omega0.{0}

def natPresentation : Presents ℕ naturals where
  code n := ordinals.val n
  inj _ _ e := Nat.cast_injective (ordinals.injective e)
  mem x := by
    constructor
    · intro m
      obtain ⟨α, lt, e⟩ := (ordinals.members _ _).mp m
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp lt
      exact ⟨n, e⟩
    rintro ⟨n, rfl⟩
    exact ordinals.into (Ordinal.natCast_lt_omega0 n)

theorem nat_lt {m n : ℕ} : V.mem (natPresentation.code m) (natPresentation.code n) ↔ m < n :=
  ordinals.lt.trans Nat.cast_lt

end InfinitaryCombinatorics.DoddJensen
