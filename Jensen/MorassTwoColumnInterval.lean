import MorassTwoJointColumns

/-! # The first interval met by a set of columns

Use the least label in the upward closure, if there is one.
This works even when the marks are sparse or bounded. No ranking
of the full column order is used to choose the interval.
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

set_predicate ClearInterval_d / morassTwoClearInterval_m (G i u w) in M :=
  ⟪∀ l v, Cell_d(G,i,l,v) → v ∈ w → v ∈ u⟫

set_predicate ColumnInterval_d / morassTwoColumnInterval_m (D U p J G r t) in M :=
  ⟪∀ s l, Column_d(D,U,p,s) → ColumnTag_d(J,G,s,l) → ColumnLt_d(s,t) → ColumnLt_d(s,r)⟫

set_predicate MeetsBelow_d / morassTwoMeetsBelow_m (X t) in M :=
  ⟪∃ r ∈ X, Same_d(r,t) ∨ ColumnLt_d(r,t)⟫

namespace ColumnLabels_d
variable (labels : ColumnLabels_d D U H p J δ G)
include labels

theoremₛ clear (ctx : Along Z D N U V H p)
    (cr : Column_d D U p r)
    (h : ColumnInterval_d D U p J G r t) (ij : M.mem i J)
    (iu : Rd_entry_d i u r) (iw : Rd_entry_d i w t) : ClearInterval_d G i u w := by
  intro l v c vw
  obtain ⟨_,cs,iv⟩ := ctx.column (labels.2.2.2.1 _ ij _ _ c).2
  exact (ctx.test cs cr iv iu).mp (h _ l cs ⟨i,ij,v,iv,c⟩ ⟨i,v,w,iv,iw,vw⟩)

theoremₛ first_interval (ctx : Along Z D N U V H p)
    (all : ∀ r, M.mem r X → Column_d D U p r) (ne : ∃ r, M.mem r X) :
    ∃ t, M.mem t X ∧ ∀ r, M.mem r X → ColumnLt_d r t → ColumnInterval_d D U p J G r t := by
  obtain ⟨T,read⟩ := ctx.column_set
  obtainₛ Y, add := ⟪s ∈ T | MeetsBelow_d(X,s)⟫
  have col s (m : M.mem s Y) := (read _).mp ((add _).mp m).1
  have before (r s) (a : M.mem r X) (c : Column_d D U p s) (h : ¬ ColumnLt_d s r) :
      M.mem s Y := by
    apply (add _).mpr
    refine ⟨(read _).mpr c,r,a,?_⟩
    rcases ctx.column_cmp (all _ a) c with e|l|l
    · exact .inl e
    · exact .inr l
    exact (h l).elim
  by_cases tagged : ∃ s, M.mem s Y ∧ ∃ l, ColumnTag_d J G s l
  · obtain ⟨s,m,_,min⟩ := labels.least ctx col tagged
    obtain ⟨_,t,a,h⟩ := (add _).mp m
    refine ⟨t,a,?_⟩
    intro r b _ q l c tag qt
    apply Classical.byContradiction
    intro no
    apply min _ (before _ _ b c no) l tag
    rcases h with rfl|h
    · exact qt
    exact ctx.column_trans c (all _ a) (col _ m) qt h
  obtain ⟨t,m⟩ := ne
  refine ⟨t,m,?_⟩
  intro _ a _ _ l c tag _
  exact Classical.byContradiction fun no => tagged ⟨_,before _ _ a c no,l,tag⟩

end ColumnLabels_d

end InfinitaryCombinatorics.Jensen.MorassTwo
