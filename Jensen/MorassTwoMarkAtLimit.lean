import MorassTwoColumnMark
import MorassTwoRankedLimit

/-! # Exact pullbacks at the limit row

For reflection, a point of a terminal mark may first be labelled
at an unrelated site. Carry both presentations to a strictly later
site and use injectivity there before pulling the label back.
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

set_predicate LimitMark_d / morassTwoLimitMark_m (R y P A δ h) in M :=
  ⟪RowMark_d(R,y,δ,h) ∧ ∀ i x σ f b u v l, MarkSite_d(P,A,i,x,σ,f,b) →
    AtRow_d(R,y,i,u,v) → (rd_entry0_sat_l(l,v,h) ↔
      ∃ d, rd_entry0_sat_l(d,l,b) ∧ rd_entry0_sat_l(d,u,f))⟫

theoremₛ VerticalMarks_d.reflect_rank (marks : VerticalMarks_d D U J P A δ)
    (line : Along Z D N U V H p) (trace : Traces_d P p) (codes₀ : VerticalCodes_d P A G)
    (rank : ColumnRank_d D U p T w) (labels : ColumnLabels_d D U H p J δ G)
    (s : MarkSite_d P A i x σ f b) (m : AtColumn_d T i u v) (tag : TaggedRank_d J G T l v) :
    Cell_d G i l u := by
  obtain ⟨r,⟨j,a,t,e,c⟩,q⟩ := tag
  obtain ⟨_,_,_,_,s'⟩ := marks.2.2.1 _ a
  obtain ⟨_,th,it,jt⟩ := higher Z line.lim (line.path.idx (trace _ _ s.1)) (labels.2.1 _ a)
  obtain ⟨_,k,tj⟩ := labels.2.2.1 _ th
  have kh := labels.2.1 _ k
  have tr := (line.ord.mem kh).transitive
  obtain ⟨_,_,_,_,s₀⟩ := marks.2.2.1 _ k
  obtain ⟨_,step,val⟩ := rank.later line m (tr _ tj _ it) kh
  obtain ⟨_,step',d⟩ := marks.carry line trace codes₀ s' s₀ (tr _ tj _ jt) c
  obtain rfl := rank.injective line val (rank.move line ⟨r,e,q⟩ step')
  exact marks.pull line trace codes₀ s s₀ step d

theoremₛ VerticalMarks_d.limit_mark (marks : VerticalMarks_d D U J P A δ)
    (ctx : RankedLimit Z D N U V H L θ R) (yt : M.mem y θ) (anc : Ancestors_d V H y p)
    (trace : Traces_d P p) (arr : Arrow_d J N P) (sub : M.MemberSubset J H)
    (cof : ∀ i, M.mem i H → ∃ j, M.mem j J ∧ M.mem i j) (hit : MarksOnto_d P A δ) :
    ∃ h, LimitMark_d R y P A δ h := by
  obtain ⟨w,T,c⟩ := ctx.get_row yt
  have rank := ctx.cell_rank (ctx.cols.2 _ yt _ _ c) anc
  have line := ctx.along anc
  obtain ⟨_,code⟩ := marks.codes Z arr
  have guide := marks.guide line trace code sub cof
  obtain ⟨h,ah,read⟩ := guide.make_mark line rank (fun _ => marks.covers arr code hit)
  refine ⟨h,⟨w,T,c,ah⟩,?_⟩
  intro i x σ f b u v l s t
  have m := ctx.read yt c t
  refine (read _ _).trans (Iff.trans ?_ (code _ _ _ _ _ s _ _))
  refine ⟨marks.reflect_rank line trace code rank guide s m,?_⟩
  obtain ⟨r,e,q⟩ := m
  exact fun cell => ⟨r,⟨i,(arr.fn.bound_l s.1).1,u,e,cell⟩,q⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
