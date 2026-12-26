import InfinitaryCombinatorics.Constructible.MorassRepresentation
import InfinitaryCombinatorics.Principles.MorassTwo.Arrows
import MorassTwoOperations

/-! # Ordinal coordinates, including in nonstandard models

An axis presents exactly the members of one model ordinal in their
membership order. No well-foundedness is required in the metatheory.
The same interface is used for actual ordinal representatives and for
the external carrier of an arbitrary model's initial segment.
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
variable {M : Structure.{v}}

structure Coordinates (M : Structure.{v}) where
  zf : M.Models ZF

namespace Coordinates
variable (E : Coordinates M)

structure Axis (_E : Coordinates M) where
  ToType : Type u
  order : LinearOrder ToType
  set : M.Domain
  ord : M.IsOrdinal set
  entry : ToType → M.Domain
  inside : ∀ x, M.mem (entry x) set
  exact : ∀ z, M.mem z set → ∃ x, z = entry x
  lt : ∀ x y, M.mem (entry x) (entry y) ↔ x < y

attribute [instance] Axis.order

abbrev val (H : E.Axis.{u}) : M.Domain := H.set
abbrev point {H : E.Axis.{u}} (x : H.ToType) : M.Domain := H.entry x

variable {H : E.Axis.{u}} {i j : H.ToType}

theorem ordinal (H : E.Axis.{u}) : M.IsOrdinal (E.val H) := H.ord

theorem point_mem (i : H.ToType) : M.mem (E.point i) (E.val H) := H.inside i

theorem point_lt : M.mem (E.point i) (E.point j) ↔ i < j := H.lt _ _

theorem point_inj : Function.Injective (E.point (H := H)) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (eq ▸ E.point_lt.mpr h)).elim
  · exact h
  exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (eq ▸ E.point_lt.mpr h)).elim

theorem points {z : M.Domain} (m : M.mem z (E.val H)) :
    ∃ x : H.ToType, z = E.point x := H.exact _ m

theorem below {z : M.Domain} (m : M.mem z (E.point i)) :
    ∃ j < i, z = E.point j := by
  obtain ⟨j,rfl⟩ := E.points ((E.ordinal H).transitive _ (E.point_mem i) _ m)
  exact ⟨j,E.point_lt.mp m,rfl⟩

theorem le_d : Le_d (E.point i) (E.point j) ↔ i ≤ j := by
  constructor
  · rintro (h|h)
    · exact (E.point_inj h).le
    exact (E.point_lt.mp h).le
  intro l
  rcases l.eq_or_lt with h|h
  · exact .inl (congrArg E.point h)
  exact .inr (E.point_lt.mpr h)

theorem at_most {x : M.Domain} (h : Le_d x (E.point i)) :
    ∃ j ≤ i, x = E.point j := by
  rcases h with rfl|h
  · exact ⟨i,le_rfl,rfl⟩
  obtain ⟨j,l,rfl⟩ := E.below h
  exact ⟨j,l.le,rfl⟩

theorem last : M.SuccessorOf (E.point j) (E.point i) ↔ LastBefore i j := by
  constructor
  · intro s
    refine ⟨E.point_lt.mp s.predecessor_mem,fun k kj => ?_⟩
    exact E.le_d.mp (pred_cases E.zf s (E.point_lt.mpr kj))
  intro a z
  constructor
  · intro m
    obtain ⟨k,kj,rfl⟩ := E.below m
    rcases (a.2 k kj).eq_or_lt with rfl|l
    · exact .inr fun _ => Iff.rfl
    exact .inl (E.point_lt.mpr l)
  rintro (m|e)
  · obtain ⟨k,ki,rfl⟩ := E.below m
    exact E.point_lt.mpr (ki.trans a.1)
  exact (E.zf.1.eq_of_same_members _ _ e).symm ▸ E.point_lt.mpr a.1

theorem no_last (l : M.IsLimitOrdinal (E.point j)) : ¬ ∃ i, LastBefore i j := by
  rintro ⟨i,a⟩
  obtain ⟨_,m,n⟩ := l.2.2 _ (E.point_lt.mpr a.1)
  obtain ⟨k,kj,rfl⟩ := E.below m
  exact (a.2 _ kj).not_gt (E.point_lt.mp n)

theorem point_limit (ij : i < j) (h : ¬ ∃ k, LastBefore k j) :
    M.IsLimitOrdinal (E.point j) := by
  rcases limit_or_next E.zf ((E.ordinal H).mem (E.point_mem j)) (E.point_lt.mpr ij)
    with l|⟨k,s⟩
  · exact l
  obtain ⟨a,_,rfl⟩ := E.below s.predecessor_mem
  exact (h ⟨a,E.last.mp s⟩).elim

/-- Above a given coordinate the next index exists if the model has
already supplied its successor. No external least-element argument. -/
theorem successor_index {z : M.Domain} (s : M.SuccessorOf z (E.point i)) (ij : i < j) :
    ∃ k : H.ToType, z = E.point k := by
  have oi := (E.ordinal H).mem (E.point_mem i)
  have oj := (E.ordinal H).mem (E.point_mem j)
  have oz := KP.successor_isOrdinal (ZF.modelsKP E.zf) oi s
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP E.zf) oz oj with eq|lt|gt
  · exact ⟨j,eq⟩
  · obtain ⟨k,_,e⟩ := E.below lt
    exact ⟨k,e⟩
  exact (ij.not_ge (E.le_d.mp (pred_cases E.zf s gt))).elim

end Coordinates

namespace Ordinals
variable (E : Ordinals.{u,v} M)

include E in
theorem coordinates : Coordinates M := ⟨E.zf⟩

def axis (H : Ordinal.{u}) : E.coordinates.Axis.{u} where
  ToType := H.ToType
  order := inferInstance
  set := E.val H
  ord := E.ordinal H
  entry := E.point
  inside := E.point_mem
  exact := fun _ => E.points
  lt := fun _ _ => E.point_lt

end Ordinals
end InfinitaryCombinatorics.Constructible
