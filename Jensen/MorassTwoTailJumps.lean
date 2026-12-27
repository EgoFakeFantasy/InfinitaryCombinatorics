import MorassTwoColumnLabels

/-! # High supports suffice for a vertical minimum

Only jumps whose support is above a fixed threshold need labels.
If a first bad column existed, a final segment without a least point
would contain a least labelled column. Take a smaller column in the cut
and go far enough to read both. A later high jump at a row minimum
then produces a strictly smaller labelled column.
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

set_predicate TailJumps_d / morassTwoTailJumps_m (D U V H p z J G t w) in M :=
  ⟪∀ i e u, t ∈ i → w ∈ e → GapRecord_d(D,U,V,H,p,z,i,e,u) →
    ∃ j ∈ J, ∃ l v, Cell_d(G,j,l,v) ∧ Coalesces_d(D,U,p,j,v,i,u)⟫

namespace EndpointCut
variable (ctx : EndpointCut Z D N U V H L z p B)
  (cover : TailJumps_d D U V H p z J G t w)
include ctx cover

theoremₛ marked_floor (ti : M.mem t i) (we : M.mem w e) (f₀ : RowFloor_d B i u)
    (r₀ : GapRecord_d D U V H p z i e u) :
    ∃ r, M.mem r B ∧ Rd_entry_d i u r ∧ ∃ l, ColumnTag_d J G r l := by
  obtain ⟨r,m,h⟩ := f₀.1
  obtain ⟨j,a,l,v,c,s⟩ := cover _ _ _ ti we r₀
  exact ⟨r,m,h,l,j,a,v,((ctx.col m).read h).mpr s.symm,c⟩

theoremₛ no_labelled_descent (labels : ColumnLabels_d D U H p J δ G)
    (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e)
    (th : M.mem t H) (wz : M.mem w z) : False := by
  obtain ⟨_,_,_,ti,we,h,r₀⟩ := ctx.cofinal minimal th wz
  obtain ⟨a,m,_,tag⟩ := ctx.marked_floor cover ti we h r₀
  obtain ⟨r,mr,_,least⟩ := labels.least ctx.toAlong (fun _ b => ctx.col b) ⟨a,m,tag⟩
  obtain ⟨s,ms,i,_,_,x,y,l⟩ := ctx.lower mr
  have cs := ctx.col ms
  have cr := ctx.col mr
  obtain ⟨_,kh,ik,tk⟩ := higher Z ctx.lim (ctx.site_idx (cs.site x)) th
  obtain ⟨_,_,_,kj,wb,f',r'⟩ := ctx.cofinal minimal kh wz
  have jh := ctx.site_idx (ctx.site f'.1)
  have tr := (ctx.ord.mem jh).transitive
  obtain ⟨_,c,d,b,p₀⟩ := ctx.marked_floor cover (tr _ kj _ tk) wb f' r'
  have ij := tr _ kj _ ik
  obtain ⟨_,u⟩ := ctx.later cs x ij jh
  obtain ⟨_,v⟩ := ctx.later cr y ij jh
  have small := (ctx.le f' ⟨s,ms,u⟩).inside (ctx.ord_value cr v)
    (ctx.strict_tail cs cr x y l ij u v)
  exact least _ c b p₀ ⟨_,_,_,d,v,small⟩

end EndpointCut

theoremₛ LimitProjection.high_min (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (ap : Ancestors_d V H z p)
    (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e)
    (labels : ColumnLabels_d D U H p J δ G) (th : M.mem t H) (wz : M.mem w z)
    (cover : TailJumps_d D U V H p z J G t w) : ColumnMin_d D U p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,cut⟩ := (ctx.along ap).final_cut bad
  have h : EndpointCut Z D N U V H L z p B := ⟨cut,ln,ctx.top,ctx.hl,ap⟩
  exact h.no_labelled_descent cover labels minimal th wz

end InfinitaryCombinatorics.Jensen.MorassTwo
