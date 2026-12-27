import MorassTwoResetView

/-! # Where a projected arrow is already present

A map through a reset factors with a spare point above the first
factor. In a continuous projection its whole range therefore fits
inside some old width. Agreement with the inclusion at each image
then recovers the original graph at an earlier row.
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

theoremₛ pull_below (st : Stage Z V L) (hl : M.mem H L)
    (ij : M.mem i j) (jh : M.mem j H) (c : Cell_d V j b B) (m : Map_d V i H f)
    (small : ∀ x y, Rd_entry_d x y f → M.mem y b) : Map_d V i j f := by
  obtain ⟨p,q,u,v,w⟩ := st.factor hl ij jh m
  obtain ⟨_,d,fix⟩ := st.fixed_map (Initial.inclusions st) hl jh c
  have jl := st.down hl jh
  obtain ⟨_,_,a⟩ := st.cell (st.down jl ij)
  obtain ⟨_,_,e⟩ := st.cell hl
  have eq : p = f := by
    apply graph_eq Z (st.arrow jl a c u).fn (st.arrow hl a e m).fn
    intro x y z xy xz
    obtain ⟨t,xt,tz⟩ := st.mid hl u v m w xz
    exact (st.value jl u xy xt).trans (st.uniq hl ⟨_,v,tz⟩ ⟨_,d,fix _ (small _ _ xz)⟩)
  exact eq ▸ u

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ reset_bound (resets : ResetsAt_d V H) (m : Map_d V i H f) :
    ∃ z, M.mem z θ ∧ ∀ x y, Rd_entry_d x y f → M.mem y z := by
  obtain ⟨k,r,p,q,⟨s,a,A,c,_⟩,u,v,t⟩ := ctx.factor_reset resets m
  have rl := ctx.top.down ctx.hl v.1
  have kl := ctx.top.down rl s.predecessor_mem
  obtain ⟨_,_,d⟩ := ctx.top.cell rl
  have ab := grows ctx.top rl s c d
  obtain ⟨z,az⟩ := ctx.top.get ctx.hl v ⟨_,_,d,ab⟩
  have pr := ctx.top.raise_map (Initial.inclusions ctx.top) rl s.predecessor_mem u
  refine ⟨z,ctx.terminal ⟨_,v,az⟩,?_⟩
  intro x y xy
  obtain ⟨_,xe,ey⟩ := ctx.top.mid ctx.hl pr v m t xy
  exact (ctx.top.strict ctx.hl v ey az).mp (ctx.top.point kl c (ctx.top.bounds kl u xe).2)

theoremₛ old_iff (cof : CofinalRows_d U H θ) (moves : BottomMoves_d U H) :
    Map_d V i H f ↔ OldMap_d V H i f := by
  refine ⟨?_,fun ⟨_,jh,m⟩ => ctx.top.raise_map (Initial.inclusions ctx.top) ctx.hl jh m⟩
  intro m
  obtain ⟨_,zt,bound⟩ := ctx.reset_bound (ctx.bottom_iff.mp moves) m
  obtain ⟨k,kh,_,_,c,za⟩ := cof.2 _ zt
  obtain ⟨j,jh,ij,kj⟩ := higher Z ctx.lim m.1 kh
  obtain ⟨_,_,d⟩ := ctx.up.1.cell jh
  obtain ⟨_,e⟩ := ctx.view.2.1 _ jh _ _ d
  have sp := ctx.up.spans ctx.low ctx.ord ctx.bound
  have ab := (sp _ jh _ kj _ _ _ _ c d).1
  have tr := (ctx.up.ord jh d).transitive
  exact ⟨j,jh,pull_below ctx.top ctx.hl ij jh e m
    (fun _ _ xy => tr _ (tr _ ab _ za) _ (bound _ _ xy))⟩

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
