import MorassTwoMarkEdge
import MorassGuide
import YesMetaZFC.SetTheory.Ideal.Club

/-! # From compatible sets of readings to entire paths

The sets of levels need only be unbounded. Distinct paths are
detected by one missing edge, even for disjoint sets of levels.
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


set_predicate MarkBranch_d / morassTwoMarkBranch_m (D U V H θ i a u X) in M :=
  ⟪Oc_unbounded_d(θ,X) ∧ (∀ x ∈ X, AtMark_d(D,V,H,i,a,u,x)) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ∈ y → MarkEdge_d(D,U,V,H,i,a,u,x,y)⟫

set_predicate MarkCross_d / morassTwoMarkCross_m (D U V H i a u X Y) in M :=
  ⟪∃ x ∈ X, ∃ y ∈ Y, x ∈ y ∧ ¬ MarkEdge_d(D,U,V,H,i,a,u,x,y)⟫

set_predicate MarkThread_d / morassTwoMarkThread_m (R i u X p) in M :=
  ⟪∀ x ∈ X, ∃ v, AtRow_d(R,x,i,u,v) ∧ rd_entry0_sat_l(x,v,p)⟫

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ marked_path (b₀ : MarkBranch_d D U V H θ i a u X) :
    ∃ p, Path_d E θ p ∧ MarkThread_d R i u X p := by
  let I := pairs Z
  obtainₛ Q, _range, G, fn, read := ⟪x ∈ X ↦ v | AtRow_d(R,x,i,u,v)⟫ using I
  case total =>
    intro x l
    obtain ⟨s,t⟩ := b₀.2.1 x l
    exact ctx.point s t
  case unique =>
    intro x l v w
    exact ctx.value (ctx.terminal (b₀.2.1 x l).1)
  have guide : Guide Z E θ G := by
    refine ⟨ctx.stage,?_,?_,?_⟩
    · intro x v t
      obtain ⟨l,h⟩ := (read _ _).mp t
      have xt := ctx.terminal (b₀.2.1 x l).1
      exact ⟨xt,(ctx.label_iff xt).mpr (ctx.target_label xt h)⟩
    · intro x xt
      obtain ⟨y,l,xy⟩ := b₀.1 x xt
      obtain ⟨_,_,v⟩ := fn.2.2 _ l
      exact ⟨y,xy,_,v⟩
    intro x v y w xy t q
    obtain ⟨l,h⟩ := (read _ _).mp t
    obtain ⟨m,k⟩ := (read _ _).mp q
    exact (ctx.mark_edge (b₀.2.1 _ l).1 (b₀.2.1 _ m).1 h k).mp (b₀.2.2 _ l _ m xy)
  obtain ⟨p,h,d⟩ := guide.path
  refine ⟨p,h,fun x l => ?_⟩
  obtain ⟨_,_,e⟩ := fn.2.2 _ l
  exact ⟨_,((read _ _).mp e).2,d _ _ e⟩

theoremₛ mark_unique (b₀ : MarkBranch_d D U V H θ i a u X)
    (hp : Path_d E θ p) (hq : Path_d E θ q) (m : MarkThread_d R i u X p)
    (n : MarkThread_d R i u X q) : p = q := by
  apply hp.final ctx.stage hq
  intro j jt
  obtain ⟨x,l,jx⟩ := b₀.1 j jt
  obtain ⟨_,s,t⟩ := m _ l
  obtain ⟨_,r,d⟩ := n _ l
  obtain rfl := ctx.value (ctx.terminal (b₀.2.1 _ l).1) s r
  exact ⟨x,jx,_,t,d⟩

theoremₛ mark_cross (a₀ : MarkBranch_d D U V H θ i a u X)
    (b₀ : MarkBranch_d D U V H θ i a u Y)
    (hp : Path_d E θ p) (hq : Path_d E θ q) (m : MarkThread_d R i u X p)
    (n : MarkThread_d R i u Y q) :
    MarkCross_d D U V H i a u X Y ↔ p ≠ q := by
  constructor
  · rintro ⟨x,l,y,k,xy,bad⟩ rfl
    obtain ⟨_,s,t⟩ := m _ l
    obtain ⟨_,r,d⟩ := n _ k
    exact bad ((ctx.mark_edge (a₀.2.1 _ l).1 (b₀.2.1 _ k).1 s r).mpr (hp.edge xy t d))
  intro ne
  apply Classical.byContradiction
  intro ok
  apply ne
  apply hp.final ctx.stage hq
  intro j jt
  obtain ⟨x,l,jx⟩ := a₀.1 j jt
  obtain ⟨v,s,t⟩ := m _ l
  obtain ⟨y,k,xy⟩ := b₀.1 x (hp.idx t)
  obtain ⟨w,r,d⟩ := n _ k
  obtain ⟨_,g⟩ := hq.get (hp.idx t)
  have pr : Edge_d E x v y w := (ctx.mark_edge (a₀.2.1 _ l).1 (b₀.2.1 _ k).1 s r).mp
    (Classical.byContradiction fun no => ok ⟨x,l,y,k,xy,no⟩)
  exact ⟨x,jx,v,t,ctx.stage.uniq (hq.idx d) (hq.edge xy g d) pr ▸ g⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
