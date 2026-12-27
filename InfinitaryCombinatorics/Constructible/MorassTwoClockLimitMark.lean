import InfinitaryCombinatorics.Constructible.MorassTwoClockL
import InfinitaryCombinatorics.Constructible.MorassTwoClockCutLaw

/-! # External cofinalities of reflected endpoints

Only equality of cofinalities is used on the external side.
The common value can be smaller than the cardinal computed
inside the coded model.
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

variable {F N A : M.Domain} {u₀ : α.ToType ↪o β.ToType}
  {v₀ : γ.ToType ↪o η.ToType} {e₀ : α.ToType ↪o γ.ToType} {n₀ : β.ToType ↪o η.ToType}

theorem Represents.endpoint_square (rr : E.Represents r u₀) (mm : E.Represents m e₀)
    (nn : E.Represents n n₀) (ss : E.Represents s v₀) :
    EndpointSquare_d m r s n ↔ ∀ i, n₀ (u₀ i) = v₀ (e₀ i) := by
  constructor
  · intro sq i
    have t := sq _ _ _ _ (mm.2 i) (rr.2 i) (ss.2 _)
    exact E.point_inj (Transitions.value_unique nn.1 (nn.2 _) t)
  intro sq i j x z ij ix jz
  obtain ⟨a,rfl,rfl⟩ := mm.pair ij
  obtain rfl := Transitions.value_unique rr.1 ix (rr.2 a)
  obtain rfl := Transitions.value_unique ss.1 jz (ss.2 (e₀ a))
  exact sq a ▸ nn.2 (u₀ a)

theorem Represents.limit_marks (ss : E.Represents s v₀) (st : Stage E.zf F N)
    (bound : NarrowLevels_d F N (E.val θ)) (xn : M.mem (E.val ξ) N)
    (cx : Cell_d F (E.val ξ) (E.val η) A)
    (lim : M.IsLimitOrdinal (E.val α))
    (profile : ∀ δ, M.IsCofinality (pairs E.zf) δ (E.val α) →
      LongMarks_d (pairs E.zf) δ F (E.val ξ) s) :
    E.Skipped F ξ v₀ ∧ ξ.cof = α.cof ∧
      ∀ i, (typein (α := η.ToType) (· < ·) (v₀ i)).cof = α.cof := by
  obtain ⟨δ,cf⟩ := ZF.cofinality_exists_l (pairs E.zf) E.zf lim
  have val : ∃ τ, δ = E.val τ := by
    rcases cf.2.2 _ (lim.hasCofinalOrdinalSequence_self E.zf (pairs E.zf)) with eq|m
    · exact ⟨α,eq⟩
    obtain ⟨τ,_,rfl⟩ := (E.members _ _).mp m
    exact ⟨τ,rfl⟩
  obtain ⟨_,rfl⟩ := val
  have h := profile _ cf
  have eq := (E.cof_eq_of_internal cf).symm
  exact ⟨(ss.skipped_iff st bound xn cx).mp h.2.2.1,(E.cof_eq_of_internal h.2.1).trans eq,
    fun i => (E.cof_eq_of_internal (h.2.2.2 _ _ (ss.2 i)).2.1).trans eq⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
