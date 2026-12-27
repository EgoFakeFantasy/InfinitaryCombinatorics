import InfinitaryCombinatorics.Constructible.MorassTwoGapTransport
import InfinitaryCombinatorics.Constructible.MorassTwoFactorMarks

/-! # Reading the limit chart on native ordinals

When all labels have appeared, the partial chart on the common limit
row is an embedding of the whole label ordinal. The graph test is bidirectional.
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
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ δ β ν α κ : Ordinal.{u}}
variable {om h a i D A N U H F K W R t m g f c : M.Domain}
variable {p : σ.ToType ↪o δ.ToType} {q : σ.ToType ↪o β.ToType}
  {r : δ.ToType ↪o ν.ToType} {s : β.ToType ↪o ν.ToType}

variable {S G J B : M.Domain}

theorem full_guide (last : MarkedEnd_d (E.val κ) D h S R J F U)
    (guide : OrderGuide_d D S R (E.val α) G)
    (used : ∀ z : α.ToType, ∃ i, M.mem i S ∧ ∃ x, Cell_d G i (E.point z) x) :
    ∃ B C, ∃ ν < κ, ∃ s : α.ToType ↪o ν.ToType,
      GuideFront_d F h S R G U (E.val α) B ∧ Cell_d F h (E.val ν) C ∧ E.Represents B s ∧
      ∀ z y, MarkImage_d G U (E.point z) (E.point y) ↔ s z = y := by
  obtain ⟨A,B,b⟩ := last.2 _ _ guide
  have hA : A = E.val α := by
    apply b.full E.zf guide
    intro z za
    obtain ⟨v,rfl⟩ := E.points za
    exact used v
  subst A
  obtain ⟨w,C,c,a⟩ := b.2.1
  obtain ⟨ν,lt,rfl⟩ := (E.members _ _).mp
    (last.1.1.2.2.2 _ last.1.1.1.predecessor_mem _ _ c)
  obtain ⟨s,p⟩ := represents_iff.mpr a
  refine ⟨B,C,ν,lt,s,b,c,p,?_⟩
  intro z y
  rw [← b.2.2.1]
  exact ⟨fun e => E.point_inj (a.eq (p.2 z) e),fun e => e ▸ p.2 z⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
