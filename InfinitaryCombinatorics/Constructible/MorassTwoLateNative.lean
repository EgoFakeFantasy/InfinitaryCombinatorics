import InfinitaryCombinatorics.Constructible.MorassTwoWideMarks
import InfinitaryCombinatorics.Constructible.MorassInL

/-! # Cofinalities of the marked points in native ordinals

Internal regularity of κ is never used as external regularity.
The coded cofinal sequences identify the native cofinalities with
the cofinality of κ.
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

variable {F V : M.Domain} {p₀ : γ.ToType ↪o ν.ToType} {s₀ : γ.ToType ↪o η.ToType}
  {d₀ : ν.ToType ↪o η.ToType}

def LateAnchor (E : Ordinals.{u,v} M) (κ θ ξ : Ordinal.{u}) (F V g q d : M.Domain)
    (p : γ.ToType ↪o ν.ToType) (s : γ.ToType ↪o η.ToType)
    (t : ν.ToType ↪o η.ToType) : Prop :=
  E.Anchor κ θ ξ F V g q d p s t ∧ E.Skipped F ξ s ∧
    M.IsCofinality (pairs E.zf) (E.val κ) (E.val ξ)

theorem LateAnchor.long_marks (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀) :
    LongMarks_d (pairs E.zf) (E.val κ) F (E.val ξ) q := by
  have perm := h.1.skipped_iff.mpr h.2.1
  obtain ⟨_,seq⟩ := h.2.2.2.1
  refine ⟨seq.1,h.2.2,perm,?_⟩
  intro i y e
  obtain ⟨mark,_,_,_,⟨_,_,ck,xa⟩,⟨_,cx⟩,ss⟩ := h.1.1
  obtain ⟨_,_,tower,_⟩ := mark.2.1.top ck
  have low := (tower.upper (E.ordinal θ)).low
  exact (perm _ _ e).profile low (low.down tower.2.1.predecessor_mem xa)
    seq.1 ⟨_,_,cx,(ss.1.bound_l e).2⟩ h.2.2

theorem LateAnchor.cofinalities (h : E.LateAnchor κ θ ξ F V g q d p₀ s₀ d₀) :
    ξ.cof = κ.cof ∧ ∀ i, (typein (α := η.ToType) (· < ·) (s₀ i)).cof = κ.cof := by
  refine ⟨E.cof_eq_of_internal h.2.2,fun i => ?_⟩
  have ss := h.1.1.2.2.2.2.2.2
  exact E.cof_eq_of_internal (h.long_marks.2.2.2 _ _ (ss.2 i)).2.1

theorem late_anchor_iff :
    LateTop_d (pairs E.zf) (E.val κ) (E.val θ) (E.val γ) F V x g q d ↔
      ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType, ∃ s : γ.ToType ↪o η.ToType,
      ∃ t : ν.ToType ↪o η.ToType, x = E.val ξ ∧ E.LateAnchor κ θ ξ F V g q d p s t := by
  constructor
  · rintro ⟨a,_,cf,perm,_⟩
    obtain ⟨_,_,_,_,_,_,rfl,mark⟩ := anchor_iff.mp a
    exact ⟨_,_,_,_,_,_,rfl,mark,mark.skipped_iff.mp perm,cf⟩
  rintro ⟨ξ,_,_,_,_,_,rfl,h⟩
  exact ⟨anchor_iff.mpr ⟨ξ,_,_,_,_,_,rfl,h.1⟩,h.long_marks⟩

theorem late_anchor_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    γ < θ ↔ ∃ F V g q d, ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType,
      ∃ s : γ.ToType ↪o η.ToType, ∃ t : ν.ToType ↪o η.ToType,
        E.LateAnchor κ θ ξ F V g q d p s t := by
  rw [← E.lt,late_top_iff base ht (E.ordinal γ)]
  constructor
  · rintro ⟨_,_,_,_,_,_,h⟩
    obtain ⟨_,_,_,_,_,_,_,v⟩ := late_anchor_iff.mp h
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,v⟩
  rintro ⟨_,_,_,_,_,ξ,_,_,_,_,_,v⟩
  exact ⟨_,_,_,_,_,_,late_anchor_iff.mpr ⟨ξ,_,_,_,_,_,rfl,v⟩⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
