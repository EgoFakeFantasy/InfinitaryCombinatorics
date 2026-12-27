import InfinitaryCombinatorics.Constructible.MorassTwoNativeDifference
import InfinitaryCombinatorics.Constructible.MorassTwoRungL

/-! # The exact change of first differences along a rail

For any two coded horizontal arrows, the new set of first differences
is the direct image of the old one. The same function sends order gaps
to order gaps. It may introduce other gaps.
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

variable {N H : M.Domain} {f₀ e₀ : σ.ToType ↪o τ.ToType}
  {g₀ r₀ : δ.ToType ↪o γ.ToType} {d₀ : σ.ToType ↪o δ.ToType}

theorem branch_image (ctx : UpperDiagram E.zf D N U H) (jh : M.mem j H)
    (branch : BranchAction_d D U j) (rail : Rail_d U i x z j y w m)
    (pg : PointGraph_d D x y m d) (dd : E.Represents d d₀)
    (one : Rung_d D U i x z f j y w g) (two : Rung_d D U i x z e j y w r)
    (ff : E.Represents f f₀) (ee : E.Represents e e₀)
    (gg : E.Represents g g₀) (rr : E.Represents r r₀) :
    firstDifferences g₀ r₀ = d₀ '' firstDifferences f₀ e₀ ∧
      d₀ '' orderGaps f₀ ⊆ orderGaps g₀ := by
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  have ih := ctx.ord.transitive _ jh _ rail.1.1
  have zn := ctx.low.down (ctx.bound _ ih _ _ ci) za
  have xn := ctx.low.down zn one.1.1
  have em := (ctx.stages.row jh cj).map ci rail.1
  have xa := (ctx.stages.ord ih ci).transitive _ za _ one.1.1
  have lab (a : σ.ToType) := (ctx.low.bounds zn one.1 (ff.2 a)).1
  have pt (a : σ.ToType) := pg.2.1 _ _ (lab a) (dd.2 a)
  obtain ⟨first,gap⟩ := branch _ _ _ _ _ _ _ _ rail one
  constructor
  · ext b
    rw [← gg.first_diff rr,first _ _ _ two]
    constructor
    · rintro ⟨_,p,h⟩
      obtain ⟨a,mem,rfl⟩ := (ff.first_entry ee _).mp h
      exact ⟨a,mem,E.point_inj (dd.arrow.eq (dd.2 a)
        (pg.read em ctx.low xn (.inr xa) (lab a) p))⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨_,pt a,(ff.first_diff ee a).mpr h⟩
  rintro _ ⟨a,h,rfl⟩
  exact (gg.order_gaps _).mp (gap _ _ (pt a) ((ff.order_gaps _).mpr h))

end Ordinals
end InfinitaryCombinatorics.Constructible
