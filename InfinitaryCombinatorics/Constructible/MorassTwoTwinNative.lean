import InfinitaryCombinatorics.Constructible.MorassTwoTwinChange
import InfinitaryCombinatorics.Constructible.MorassTwoNativeChange

/-! # The exact jump set after an earlier move

Express the two contributions to the gap set on the native source order.
The inherited term may be dropped precisely when the new term covers it.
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

def TransportedComparison (p : σ.ToType ↪o δ.ToType) (q : σ.ToType ↪o β.ToType)
    (r : δ.ToType ↪o ν.ToType) (s : β.ToType ↪o ν.ToType) (h : δ.ToType ↪o α.ToType) : Prop :=
  (∀ x y, r x = s y ↔ ∃ i, p i = x ∧ q i = y) ∧
    orderGaps r = orderGaps h ∪ p '' orderGaps q

variable {f₀ : σ.ToType ↪o δ.ToType} {t₀ : σ.ToType ↪o β.ToType}
  {m₀ : δ.ToType ↪o ν.ToType} {g₀ : β.ToType ↪o ν.ToType} {d₀ : δ.ToType ↪o α.ToType}

theorem Represents.transported_change (a : E.Represents f f₀) (b : E.Represents t t₀)
    (c : E.Represents m m₀) (e : E.Represents g g₀) (u : E.Represents d d₀) :
    TransportedChange_d t f g d m ↔ TransportedComparison f₀ t₀ m₀ g₀ d₀ := by
  have read (x : δ.ToType) :
      (ArrowGap_d d (E.point x) ∨ ∃ i, Rd_entry_d i (E.point x) f ∧ ArrowGap_d t i) ↔
        x ∈ orderGaps d₀ ∪ f₀ '' orderGaps t₀ := by
    rw [Set.mem_union,← u.order_gaps]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨_,ix,h⟩
      obtain ⟨i,rfl,r⟩ := a.pair ix
      exact ⟨i,(b.order_gaps _).mp h,E.point_inj r.symm⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨_,a.2 i,(b.order_gaps _).mpr h⟩
  constructor
  · intro h
    refine ⟨(a.mark_pullback b c e).mp h.1,Set.ext fun x => ?_⟩
    exact (c.order_gaps x).symm.trans ((h.2 _).trans (read x))
  rintro ⟨h,k⟩
  refine ⟨(a.mark_pullback b c e).mpr h,?_⟩
  intro x
  constructor
  · intro jump
    obtain ⟨_,xy,_⟩ := id jump
    obtain ⟨x,rfl,_⟩ := c.pair xy
    exact (read x).mpr (k ▸ (c.order_gaps x).mp jump)
  intro j
  have src : M.mem x (E.val δ) := by
    rcases j with ⟨_,xy,_⟩|⟨_,ix,_⟩
    · exact (u.1.bound_l xy).1
    exact (a.1.bound_l ix).2
  obtain ⟨x,rfl⟩ := E.points src
  exact (c.order_gaps x).mpr (k.symm ▸ (read x).mp j)

theorem TransportedComparison.exact_iff (h : TransportedComparison f₀ t₀ m₀ g₀ d₀) :
    ExactComparison f₀ t₀ m₀ g₀ ↔ orderGaps d₀ ⊆ f₀ '' orderGaps t₀ := by
  refine ⟨fun e x a => ?_,fun a => ⟨h.1,?_⟩⟩
  · rw [← e.2,h.2]
    exact Or.inl a
  exact h.2.trans (Set.union_eq_right.mpr a)

end Ordinals
end InfinitaryCombinatorics.Constructible
