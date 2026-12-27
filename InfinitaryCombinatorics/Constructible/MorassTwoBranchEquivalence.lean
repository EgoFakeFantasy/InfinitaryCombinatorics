import InfinitaryCombinatorics.Constructible.MorassTwoNativeBranch

/-! # Returning to the same coded horizontal maps

The map between the two source widths and all four horizontal graphs
are read from the original tower. The converse recovers the assertion
for all internal inputs, including those with no assumed antecedent.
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

variable {N H : M.Domain}

def ReadsBranches (E : Ordinals.{u,v} M) (D U j : M.Domain) : Prop :=
  ∀ i x z y w m f g e r, Rail_d U i x z j y w m →
    Rung_d D U i x z f j y w g → Rung_d D U i x z e j y w r →
    ∃ (d : M.Domain) (σ τ δ γ : Ordinal.{u}) (d₀ : σ.ToType ↪o δ.ToType)
      (f₀ e₀ : σ.ToType ↪o τ.ToType) (g₀ r₀ : δ.ToType ↪o γ.ToType),
      PointGraph_d D x y m d ∧ E.Represents d d₀ ∧ E.Represents f f₀ ∧ E.Represents e e₀ ∧
      E.Represents g g₀ ∧ E.Represents r r₀ ∧
      firstDifferences g₀ r₀ = d₀ '' firstDifferences f₀ e₀ ∧ d₀ '' orderGaps f₀ ⊆ orderGaps g₀

theorem ReadsBranches.internal (read : E.ReadsBranches D U j)
    (ctx : UpperDiagram E.zf D N U H) (jh : M.mem j H) : BranchAction_d D U j := by
  intro i x z y w m f g rail one
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  have ih := ctx.ord.transitive _ jh _ rail.1.1
  have zn := ctx.low.down (ctx.bound _ ih _ _ ci) za
  have xn := ctx.low.down zn one.1.1
  have em := (ctx.stages.row jh cj).map ci rail.1
  have xa := (ctx.stages.ord ih ci).transitive _ za _ one.1.1
  constructor
  · intro e r t two
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pg,dd,ff,ee,gg,rr,h,_⟩ :=
      read _ _ _ _ _ _ _ _ _ _ rail one two
    rw [gg.first_entry rr,h]
    constructor
    · rintro ⟨_,⟨a,b,rfl⟩,rfl⟩
      have lab := (ctx.low.bounds zn one.1 (ff.2 a)).1
      exact ⟨_,pg.2.1 _ _ lab (dd.2 a),(ff.first_diff ee a).mpr b⟩
    rintro ⟨s,pt,diff⟩
    obtain ⟨a,b,rfl⟩ := (ff.first_entry ee s).mp diff
    have lab := (ctx.low.bounds zn one.1 (ff.2 a)).1
    exact ⟨_,⟨a,b,rfl⟩,dd.arrow.eq (pg.read em ctx.low xn (.inr xa) lab pt) (dd.2 a)⟩
  intro s t pt gap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pg,dd,ff,_,gg,_,_,h⟩ :=
    read _ _ _ _ _ _ _ _ _ _ rail one one
  obtain ⟨_,sx,_⟩ := id gap
  obtain ⟨a,rfl,_⟩ := ff.pair sx
  have lab := (ctx.low.bounds zn one.1 sx).1
  obtain rfl := dd.arrow.eq (pg.read em ctx.low xn (.inr xa) lab pt) (dd.2 a)
  exact (gg.order_gaps _).mpr (h ⟨a,(ff.order_gaps _).mp gap,rfl⟩)

theorem branches_iff (ctx : UpperDiagram E.zf D N U H) (jh : M.mem j H)
    (small : NarrowLevels_d D N (E.val κ)) :
    BranchAction_d D U j ↔ E.ReadsBranches D U j := by
  refine ⟨?_,fun r => r.internal ctx jh⟩
  intro branch i x z y w m f g e r rail one two
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  obtain ⟨_,_,cj,wb⟩ := rail.target ctx jh
  have ih := ctx.ord.transitive _ jh _ rail.1.1
  have zn := ctx.low.down (ctx.bound _ ih _ _ ci) za
  have wn := ctx.low.down (ctx.bound _ jh _ _ cj) wb
  have xn := ctx.low.down zn one.1.1
  have yn := ctx.low.down wn one.2.1.1
  have width (k) (kn : M.mem k N) : ∃ α A, Cell_d D k (E.val α) A := by
    obtain ⟨_,_,c⟩ := ctx.low.cell kn
    obtain ⟨_,_,rfl⟩ := (E.members _ _).mp (small _ kn _ _ c)
    exact ⟨_,_,c⟩
  obtain ⟨_,_,cx⟩ := width _ xn
  obtain ⟨_,_,cy⟩ := width _ yn
  obtain ⟨_,_,cz⟩ := width _ zn
  obtain ⟨_,_,cw⟩ := width _ wn
  have em := (ctx.stages.row jh cj).map ci rail.1
  have xa := (ctx.stages.ord ih ci).transitive _ za _ one.1.1
  obtain ⟨_,pg⟩ := em.point_graph ctx.low xn yn (.inr xa) rail.2.2.2.1
  obtain ⟨_,dd⟩ := represents_iff.mpr (pg.arrow ctx.low xn yn cx cy)
  obtain ⟨_,ff⟩ := represents_iff.mpr (ctx.low.arrow zn cx cz one.1)
  obtain ⟨_,ee⟩ := represents_iff.mpr (ctx.low.arrow zn cx cz two.1)
  obtain ⟨_,gg⟩ := represents_iff.mpr (ctx.low.arrow wn cy cw one.2.1)
  obtain ⟨_,rr⟩ := represents_iff.mpr (ctx.low.arrow wn cy cw two.2.1)
  exact ⟨_,_,_,_,_,_,_,_,_,_,pg,dd,ff,ee,gg,rr,
    branch_image ctx jh branch rail pg dd one two ff ee gg rr⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
