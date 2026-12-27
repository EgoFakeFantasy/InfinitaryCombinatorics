import InfinitaryCombinatorics.Constructible.MorassTwoLateNative
import InfinitaryCombinatorics.Constructible.MorassTwoClockLaw
import InfinitaryCombinatorics.Constructible.MorassTwoCrownEncode

/-! # A continuous cofinal sequence of physical levels

Read the chosen levels as a native order embedding. Cofinality
and continuity are ordinary order properties of these ordinals.
The lifted lists retain the original internal table.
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

variable {Γ C F V N R : M.Domain} {B : OrdinalDiagram κ κ} {Q : OrdinalCone B γ}
  {P : κ.ToType ↪o ξ.ToType} {T : γ.ToType ↪o η.ToType}
  {W : κ.ToType → Ordinal.{u}} {U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType}

def IsLevelSequence (P : κ.ToType ↪o ξ.ToType) : Prop :=
  (∀ i, κ < typein (α := ξ.ToType) (· < ·) (P i)) ∧
  (∀ y, ∃ i, y < P i) ∧
  ∀ i, (∃ j, j < i) → (∀ j < i, ∃ k < i, j < k) →
    ∀ y < P i, ∃ j < i, y < P j

theorem Represents.level_sequence (rep : E.Represents p P)
    (clock : SlotClock_d C (E.val κ) F (E.val ξ) q p) : IsLevelSequence P := by
  refine ⟨fun i => E.lt.mp (clock.2.1 _ _ (rep.2 i)),?_,?_⟩
  · intro y
    obtain ⟨_,_,e,m⟩ := clock.2.2.1 _ (E.point_mem y)
    obtain ⟨i,rfl,rfl⟩ := rep.pair e
    exact ⟨i,E.point_lt.mp m⟩
  rintro i ⟨j,ji⟩ up y yi
  have lim : M.IsLimitOrdinal (E.point i) := by
    refine ⟨E.ordinal _,⟨_,E.point_lt.mpr ji⟩,?_⟩
    intro a ai
    obtain ⟨l,li,rfl⟩ := E.below ai
    obtain ⟨k,ki,lk⟩ := up l li
    exact ⟨_,E.point_lt.mpr ki,E.point_lt.mpr lk⟩
  obtain ⟨_,l,_,e,m⟩ := clock.2.2.2.1 _ _ (rep.2 i) lim _ (E.point_lt.mpr yi)
  obtain ⟨k,rfl,rfl⟩ := rep.pair e
  exact ⟨k,E.point_lt.mp l,E.point_lt.mp m⟩

structure ReadsClock (E : Ordinals.{u,v} M) (F p t R : M.Domain)
    (B : OrdinalDiagram κ κ) (P : κ.ToType ↪o ξ.ToType) (T : γ.ToType ↪o η.ToType)
    (W : κ.ToType → Ordinal.{u}) (U₀ : ∀ i, (B.width i).ToType ↪o (W i).ToType) : Prop where
  levels : E.Represents p P
  last : E.Represents t T
  target : ∃ A, Cell_d F (E.val ξ) (E.val η) A
  table : ∃ X, Fn0_d (E.val κ) X R
  rows : ∀ i, ∃ r A, Rd_entry_d (E.point i) r R ∧
    Cell_d F (E.point (P i)) (E.val (W i)) A ∧ E.Represents r (U₀ i)

theorem ReadsClock.row (h : E.ReadsClock F p t R B P T W U₀)
    {i : κ.ToType} (e : Rd_entry_d (E.point i) r R) :
    E.Represents r (U₀ i) := by
  obtain ⟨_,fn⟩ := h.table
  obtain ⟨_,_,v,_,rep⟩ := h.rows i
  exact Transitions.value_unique fn v e ▸ rep

end Ordinals
end InfinitaryCombinatorics.Constructible
