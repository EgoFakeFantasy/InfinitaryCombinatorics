import MorassTwoChargedLeg
import MorassTwoExposedLaw
import MorassTwoTailJumps

/-! # Testing only intervals containing late jumps

In a final segment without a least element, sufficiently late row
minima yield jump records below any specified column in the segment.
If this segment contains a mark, take the first one. Otherwise use a
late record in the unmarked tail. In both cases it suffices to read
the interval below that single endpoint through an earlier coordinate.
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

set_predicate LateRecord_d / morassTwoLateRecord_m (D U V H y p k w r) in M :=
  ⟪∃ i e u, k ∈ i ∧ w ∈ e ∧ rd_entry0_sat_l(i,u,r) ∧ GapRecord_d(D,U,V,H,p,y,i,e,u)⟫

set_predicate HighEnds_d / morassTwoHighEnds_m (D U V H y p J G k w) in M :=
  ⟪∀ t, Column_d(D,U,p,t) →
    ((∃ l, ColumnTag_d(J,G,t,l)) ∨ (IntervalTail_d(D,U,p,J,G,t) ∧
      LateRecord_d(D,U,V,H,y,p,k,w,t))) →
    (∃ r, Column_d(D,U,p,r) ∧ LateRecord_d(D,U,V,H,y,p,k,w,r) ∧
      ColumnLt_d(r,t) ∧ ColumnInterval_d(D,U,p,J,G,r,t)) →
    IntervalVisit_d(D,V,H,y,J,G,t)⟫

theoremₛ CoveredEnds_d.high (test : CoveredEnds_d D U V H y p J G) :
    HighEnds_d D U V H y p J G k w := by
  rintro _ c a ⟨_,d,_,l,h⟩
  exact test _ c ⟨_,d,l,h⟩ (a.imp_right And.left)

namespace EndpointCut
variable (cut : EndpointCut Z D N U V H L y p B)
include cut

theoremₛ late_below (minimal : ∀ x, M.mem x y → ¬ BadColumn_d D U V H x)
    (kh : M.mem k H) (wy : M.mem w y) (m : M.mem t B) :
    ∃ r, M.mem r B ∧ LateRecord_d D U V H y p k w r ∧ ColumnLt_d r t := by
  obtain ⟨_,a,i,_,_,is',it,l⟩ := cut.lower m
  have cs := cut.col a
  have ct := cut.col m
  obtain ⟨_,lh,il,kl⟩ := higher Z cut.lim (cut.site_idx (cs.site is')) kh
  obtain ⟨j,e,u,lj,we,f,g⟩ := cut.cofinal minimal lh wy
  have jh := cut.site_idx (cut.site f.1)
  have tr := (cut.ord.mem jh).transitive
  have ij := tr _ lj _ il
  obtain ⟨_,js⟩ := cut.later cs is' ij jh
  obtain ⟨v,jt⟩ := cut.later ct it ij jh
  obtain ⟨r,b,jr⟩ := f.1
  have uv := (cut.le f ⟨_,a,js⟩).inside (cut.ord_value ct jt) (cut.strict_tail cs ct is' it l ij js jt)
  exact ⟨r,b,⟨j,e,u,tr _ lj _ kl,we,jr,g⟩,j,u,v,jr,jt,uv⟩

theoremₛ first_end (minimal : ∀ x, M.mem x y → ¬ BadColumn_d D U V H x)
    (labels : ColumnLabels_d D U H p J δ G) (kh : M.mem k H) (wy : M.mem w y) :
    ∃ t, M.mem t B ∧ ((∃ l, ColumnTag_d J G t l) ∨
      (IntervalTail_d D U p J G t ∧ LateRecord_d D U V H y p k w t)) ∧
    ∀ s, M.mem s B → ColumnLt_d s t → ColumnInterval_d D U p J G s t := by
  have lower (s q) (a : M.mem s B) (c : Column_d D U p q)
      (out : ¬ M.mem q B) : ColumnLt_d q s := by
    rcases cut.column_cmp c (cut.col a) with rfl|l|l
    · exact (out a).elim
    · exact l
    exact (out (cut.upper a c l)).elim
  by_cases marked : ∃ r, M.mem r B ∧ ∃ l, ColumnTag_d J G r l
  · obtain ⟨t,m,tag,min⟩ := labels.least cut.toAlong (fun _ a => cut.col a) marked
    exact ⟨t,m,.inl tag,fun s a _ q l c b h => lower _ _ a c fun n => min q n l b h⟩
  obtain ⟨_,b⟩ := cut.ne
  obtain ⟨t,m,g,_⟩ := cut.late_below minimal kh wy b
  have tail (s) (a : M.mem s B) : IntervalTail_d D U p J G s :=
    fun q l c tag => lower _ _ a c fun n => marked ⟨q,n,l,tag⟩
  exact ⟨t,m,.inr ⟨tail t m,g⟩,fun s a _ q l c tag _ => tail s a q l c tag⟩

end EndpointCut

theoremₛ LimitProjection.interval_min (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (ap : Ancestors_d V H y p)
    (minimal : ∀ x, M.mem x y → ¬ BadColumn_d D U V H x)
    (labels : ColumnLabels_d D U H p J δ G) (kh : M.mem k H) (wy : M.mem w y)
    (test : HighEnds_d D U V H y p J G k w) : ColumnMin_d D U p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,seg⟩ := (ctx.along ap).final_cut bad
  have cut : EndpointCut Z D N U V H L y p B := ⟨seg,ln,ctx.top,ctx.hl,ap⟩
  obtain ⟨t,m,kind,first⟩ := cut.first_end minimal labels kh wy
  obtain ⟨r,a,jump,l⟩ := cut.late_below minimal kh wy m
  have visit := test t (seg.col m) kind ⟨r,seg.col a,jump,l,first r a l⟩
  obtain ⟨_,b,min⟩ := visit.least ctx ap labels
    (fun x xy q h => Classical.byContradiction fun no => minimal x xy ⟨q,h,no⟩)
    (fun _ c => seg.col c) m first
  obtain ⟨_,d,e⟩ := seg.lower b
  exact min _ d e

end InfinitaryCombinatorics.Jensen.MorassTwo
