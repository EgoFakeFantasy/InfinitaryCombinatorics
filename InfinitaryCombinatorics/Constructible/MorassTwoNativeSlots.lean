import InfinitaryCombinatorics.Constructible.MorassTwoNativeDisplay

/-! # Least unused values at a family of cuts

The unused value lies strictly below the selected image and is
the least strict upper bound of the preceding values. The graph
equivalence also identifies the entries at arbitrary internal points.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {h : M.Domain}
variable {m₀ : δ.ToType ↪o γ.ToType} {g₀ : γ.ToType ↪o ν.ToType}
  {q₀ h₀ t₀ : γ.ToType ↪o η.ToType} {d₀ : ν.ToType ↪o η.ToType}
  {p₀ : δ.ToType ↪o ν.ToType}

def FillsGaps (g₀ : γ.ToType ↪o ν.ToType) (d₀ : ν.ToType ↪o η.ToType)
    (h₀ : γ.ToType ↪o η.ToType) : Prop :=
  ∀ j, h₀ j < d₀ (g₀ j) ∧ IsLeast {y | ∀ x < g₀ j, d₀ x < y} (h₀ j)

theorem Represents.gap_slot (dd : E.Represents d d₀) (x : ν.ToType) (y : η.ToType) :
    GapSlot_d d (E.point x) (E.point y) ↔ ∀ z < x, d₀ z < y := by
  constructor
  · intro s z zx
    exact E.point_lt.mp (s _ (E.point_lt.mpr zx) _ (dd.2 z))
  intro h _ ux _ e
  obtain ⟨z,zx,rfl⟩ := E.below ux
  rw [dd.arrow.eq e (dd.2 z)]
  exact E.point_lt.mpr (h z zx)

theorem Represents.first_slot (dd : E.Represents d d₀) (x : ν.ToType) (y : η.ToType) :
    FirstSlot_d d (E.point x) (E.point (d₀ x)) (E.point y) ↔
      y < d₀ x ∧ IsLeast {b | ∀ z < x, d₀ z < b} y := by
  constructor
  · rintro ⟨l,c,min⟩
    refine ⟨E.point_lt.mp l,(dd.gap_slot _ _).mp c,?_⟩
    intro b hb
    exact le_of_not_gt fun by' => min _ (E.point_lt.mpr by') ((dd.gap_slot _ _).mpr hb)
  rintro ⟨l,c,min⟩
  refine ⟨E.point_lt.mpr l,(dd.gap_slot _ _).mpr c,?_⟩
  intro t ty cut
  obtain ⟨b,lt,rfl⟩ := E.below ty
  exact (not_le.mpr lt) (min ((dd.gap_slot _ _).mp cut))

theorem Represents.fills_gaps (gg : E.Represents g g₀) (dd : E.Represents d d₀)
    (hh : E.Represents h h₀) : GapSlots_d g d h ↔ FillsGaps g₀ d₀ h₀ := by
  constructor
  · intro slots j
    obtain ⟨_,_,a,b,c⟩ := (slots _ _).mp (hh.2 j)
    rw [gg.arrow.eq a (gg.2 j)] at b c
    rw [dd.arrow.eq b (dd.2 _)] at c
    exact (dd.first_slot _ _).mp c
  intro fill i z
  constructor
  · intro iz
    obtain ⟨j,rfl,rfl⟩ := hh.pair iz
    exact ⟨_,_,gg.2 j,dd.2 _,(dd.first_slot _ _).mpr (fill j)⟩
  rintro ⟨_,_,a,b,c⟩
  obtain ⟨j,rfl,rfl⟩ := gg.pair a
  rw [dd.arrow.eq b (dd.2 _)] at c
  obtain ⟨y,_,rfl⟩ := E.below c.1
  have eq := ((dd.first_slot _ _).mp c).2.unique (fill j).2
  rw [eq]
  exact hh.2 _

end Ordinals
end InfinitaryCombinatorics.Constructible
