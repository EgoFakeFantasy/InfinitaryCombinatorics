import MorassTwoColumnInterval

/-! # Testing the interval at separate representative stages

The earlier coordinate x is fixed for the top point of the interval.
The witnessing rectangles, arrows and stages may vary. Common-image
agreement turns pairs ending at that point into pairwise comparisons
through x.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate IntervalSource_d / morassTwoIntervalSource_m (D V H G x y i w) in M :=
  ⟪∃ a b, Rect_d(V,i,a,b,H,x,y) ∧
    ∀ u ∈ w, ClearInterval_d(G,i,u,w) → JointAt_d(D,a,b,u,w)⟫

set_predicate IntervalVisit_d / morassTwoIntervalVisit_m (D V H y J G t) in M :=
  ⟪∃ x ∈ y, ∀ i ∈ H, ∃ j ∈ J, i ∈ j ∧
    ∃ w, rd_entry0_sat_l(j,w,t) ∧ IntervalSource_d(D,V,H,G,x,y,j,w)⟫

set_predicate OpenBelow_d / morassTwoOpenBelow_m (D U p J G t) in M :=
  ⟪∃ r, Column_d(D,U,p,r) ∧ ColumnLt_d(r,t) ∧ ColumnInterval_d(D,U,p,J,G,r,t)⟫

set_predicate IntervalCoverage_d / morassTwoIntervalCoverage_m (D U V H y p J G) in M :=
  ⟪∀ t, Column_d(D,U,p,t) → OpenBelow_d(D,U,p,J,G,t) → IntervalVisit_d(D,V,H,y,J,G,t)⟫

theoremₛ IntervalVisit_d.pairs (h : IntervalVisit_d D V H y J G t)
    (ctx : LimitProjection Z D N U V H L θ) (ap : Ancestors_d V H y p)
    (labels : ColumnLabels_d D U H p J δ G) (ct : Column_d D U p t) :
    ∃ x, M.mem x y ∧ ∀ r s, Column_d D U p r → Column_d D U p s →
      ColumnLt_d r t → ColumnLt_d s t → ColumnInterval_d D U p J G r t →
      ColumnInterval_d D U p J G s t → JointColumns_d D V H x y r s := by
  obtain ⟨x,xy,cof⟩ := h
  refine ⟨x,xy,?_⟩
  intro _ _ cr cs rt st first second
  have path₀ := ctx.along ap
  obtain ⟨_,_,_,ir,is'⟩ := path₀.pair cr cs
  obtain ⟨j,jJ,ij,w,jw,a,b,sq,cover⟩ := cof _ (path₀.site_idx (cr.site ir))
  have jh := labels.2.1 _ jJ
  obtain ⟨u,ju⟩ := path₀.later cr ir ij jh
  obtain ⟨v,jv⟩ := path₀.later cs is' ij jh
  have uw := (path₀.test cr ct ju jw).mp rt
  have vw := (path₀.test cs ct jv jw).mp st
  have one := cover _ uw (labels.clear path₀ cr first jJ ju jw)
  have two := cover _ vw (labels.clear path₀ cs second jJ jv jw)
  exact ⟨j,a,b,u,v,sq,ju,jv,one.below two ctx.low (ctx.original sq.right) uw⟩

theoremₛ IntervalVisit_d.least (h : IntervalVisit_d D V H y J G t)
    (ctx : LimitProjection Z D N U V H L θ) (ap : Ancestors_d V H y p)
    (labels : ColumnLabels_d D U H p J δ G)
    (early : ∀ x, M.mem x y → ∀ q, Ancestors_d V H x q → ColumnMin_d D U q)
    (all : ∀ r, M.mem r X → Column_d D U p r) (m : M.mem t X)
    (clear : ∀ r, M.mem r X → ColumnLt_d r t → ColumnInterval_d D U p J G r t) :
    ∃ r, M.mem r X ∧ ∀ s, M.mem s X → ¬ ColumnLt_d s r := by
  have path₀ := ctx.along ap
  obtainₛ Y, add := ⟪r ∈ X | ColumnLt_d(r,t)⟫
  by_cases hit : ∃ r, M.mem r Y
  · obtain ⟨_,xy,test⟩ := h.pairs ctx ap labels (all _ m)
    obtain ⟨_,_,ix⟩ := (all _ m).2.1
    obtain ⟨_,e,_⟩ := (all _ m).site ix
    obtain ⟨_,aq⟩ := ctx.path (ctx.target.transitive _ (ctx.at_level ap e) _ xy)
    have item r (a : M.mem r Y) := (add _).mp a
    have col r (a : M.mem r Y) := all r (item r a).1
    obtain ⟨r,a,min⟩ := ctx.minimum_across aq ap xy (early _ xy _ aq) col hit (by
      intro r s b c _
      obtain ⟨u,l⟩ := item _ b
      obtain ⟨v,k⟩ := item _ c
      exact test r s (col r b) (col s c) l k (clear _ u l) (clear _ v k))
    obtain ⟨rx,rt⟩ := item r a
    exact ⟨r,rx,fun s b l => min s ((add _).mpr ⟨b,path₀.column_trans
      (all _ b) (all _ rx) (all _ m) l rt⟩) l⟩
  exact ⟨t,m,fun s a l => hit ⟨s,(add _).mpr ⟨a,l⟩⟩⟩

theoremₛ IntervalCoverage_d.minimum (h : IntervalCoverage_d D U V H y p J G)
    (ctx : LimitProjection Z D N U V H L θ) (ap : Ancestors_d V H y p)
    (labels : ColumnLabels_d D U H p J δ G)
    (early : ∀ x, M.mem x y → ∀ q, Ancestors_d V H x q → ColumnMin_d D U q) :
    ColumnMin_d D U p := by
  intro X all ne
  have path₀ := ctx.along ap
  obtain ⟨t,m,clear⟩ := labels.first_interval path₀ all ne
  by_cases below : ∃ r, M.mem r X ∧ ColumnLt_d r t
  · obtain ⟨_,n,l⟩ := below
    exact (h _ (all _ m) ⟨_,all _ n,l,clear _ n l⟩).least ctx ap labels early all m clear
  exact ⟨t,m,fun s a l => below ⟨s,a,l⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
