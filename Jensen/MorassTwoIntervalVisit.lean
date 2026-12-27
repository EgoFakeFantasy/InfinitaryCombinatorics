import MorassTwoIntervalCoverage

/-! # Descending from the upper end of an interval

Only marked columns and a possible final unmarked segment need to be
tested. The choice of an earlier coordinate is local to the upper end.
The argument needs neither a well order on all columns nor a last mark.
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

set_predicate IntervalTail_d / morassTwoIntervalTail_m (D U p J G r) in M :=
  ⟪∀ t l, Column_d(D,U,p,t) → ColumnTag_d(J,G,t,l) → ColumnLt_d(t,r)⟫

set_predicate CoveredEnds_d / morassTwoCoveredEnds_m (D U V H y p J G) in M :=
  ⟪∀ t, Column_d(D,U,p,t) → OpenBelow_d(D,U,p,J,G,t) →
    ((∃ l, ColumnTag_d(J,G,t,l)) ∨ IntervalTail_d(D,U,p,J,G,t)) →
    IntervalVisit_d(D,V,H,y,J,G,t)⟫

theoremₛ IntervalSource_d.below (h : IntervalSource_d D V H G x y i w)
    (ctx : LimitProjection Z D N U V H L θ) (ow : M.IsOrdinal w)
    (vw : M.mem v w) (clear : ClearInterval_d G i v w) : IntervalSource_d D V H G x y i v := by
  obtain ⟨_,_,sq,hit⟩ := h
  refine ⟨_,_,sq,?_⟩
  intro u uv free
  have uw := ow.transitive _ vw _ uv
  exact (hit _ uw fun _ _ a l => free _ _ a (clear _ _ a l)).below
    (hit _ vw clear) ctx.low (ctx.original sq.right) uw

theoremₛ ColumnLabels_d.endpoint (labels : ColumnLabels_d D U H p J δ G)
    (ctx : Along Z D N U V H p) (cr : Column_d D U p r) :
    IntervalTail_d D U p J G r ∨
    ∃ t, Column_d D U p t ∧ (∃ l, ColumnTag_d J G t l) ∧
      (r = t ∨ ColumnLt_d r t) ∧ ColumnInterval_d D U p J G r t := by
  obtain ⟨T,read⟩ := ctx.column_set
  obtainₛ Y, add := ⟪s ∈ T | ¬ ColumnLt_d(s,r)⟫
  have col s (m : M.mem s Y) := (read _).mp ((add _).mp m).1
  by_cases tagged : ∃ s, M.mem s Y ∧ ∃ l, ColumnTag_d J G s l
  · obtain ⟨t,m,tag,min⟩ := labels.least ctx col tagged
    refine .inr ⟨t,col _ m,tag,?_,?_⟩
    · rcases ctx.column_cmp cr (col _ m) with h|h|h
      · exact .inl h
      · exact .inr h
      exact (((add _).mp m).2 h).elim
    intro s l c a lt
    exact Classical.byContradiction fun no =>
      min _ ((add _).mpr ⟨(read _).mpr c,no⟩) l a lt
  exact .inl fun s l c a => Classical.byContradiction fun no =>
    tagged ⟨s,(add _).mpr ⟨(read _).mpr c,no⟩,l,a⟩

theoremₛ CoveredEnds_d.coverage (test : CoveredEnds_d D U V H y p J G)
    (ctx : LimitProjection Z D N U V H L θ) (ap : Ancestors_d V H y p)
    (labels : ColumnLabels_d D U H p J δ G) : IntervalCoverage_d D U V H y p J G := by
  intro r cr below
  have path₀ := ctx.along ap
  rcases labels.endpoint path₀ cr with tail|⟨t,ct,tag,h,first⟩
  · exact test _ cr below (.inr tail)
  rcases h with rfl|rt
  · exact test _ cr below (.inl tag)
  obtain ⟨x,xy,visits⟩ := test _ ct ⟨r,cr,rt,first⟩ (.inl tag)
  obtain ⟨_,_,kz⟩ := cr.2.1
  refine ⟨x,xy,?_⟩
  intro i ih
  obtain ⟨_,lh,il,kl⟩ := higher Z ctx.lim ih (path₀.site_idx (cr.site kz))
  obtain ⟨j,jJ,lj,w,jw,src⟩ := visits _ lh
  have jh := labels.2.1 _ jJ
  have tr := (path₀.ord.mem jh).transitive
  obtain ⟨v,jv⟩ := path₀.later cr kz (tr _ lj _ kl) jh
  exact ⟨j,jJ,tr _ lj _ il,v,jv,src.below ctx (path₀.ord_value ct jw)
    ((path₀.test cr ct jv jw).mp rt) (labels.clear path₀ cr first jJ jv jw)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
