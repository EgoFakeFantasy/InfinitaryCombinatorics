import MorassTwoPanelBase

/-! # The three actions over one ordinary map

A single code works for every truncation of the source.
Use the existing bounded code space and retain the ordinary
map as the level part of all three actions.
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


set_predicate PanelPoint_d / morassTwoPanelPoint_m (R i f a u v) in M :=
  ⟪∃ x, rd_entry0_sat_l(a,x,f) ∧ AtRow_d(R,x,i,u,v)⟫

set_predicate PanelImage_d / morassTwoPanelImage_m (D U V H R i f a b e g) in M :=
  ⟪∃ x y, rd_entry0_sat_l(a,x,f) ∧ rd_entry0_sat_l(b,y,f) ∧
    PanelGraph_d(D,U,V,H,R,x,y,i,a,b,e,g)⟫

set_predicate PanelOver_d / morassTwoPanelOver_m (D U V H R E i f m) in M :=
  ⟪(∀ a x, rd_entry0_sat_l(a,x,f) → ∀ y, Level_d(m,a,y) ↔ rd_entry0_sat_l(a,y,f)) ∧
    (∀ a x u v, rd_entry0_sat_l(a,x,f) → Label_d(E,a,u) →
      (Point_d(m,a,u,v) ↔ AtRow_d(R,x,i,u,v))) ∧
    ∀ a b x y e g, rd_entry0_sat_l(a,x,f) → rd_entry0_sat_l(b,y,f) → Leg_d(E,a,b,e) →
      (Image_d(m,a,b,e,g) ↔ PanelGraph_d(D,U,V,H,R,x,y,i,a,b,e,g))⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ former (r : Edge_d V i a H x) : OldLevel_d U H a :=
  ⟨_,r.lt,ctx.early r⟩

theoremₛ former_mem (r : Edge_d V i a H x) : M.mem a θ := by
  obtain ⟨_,_,c,l⟩ := ctx.early r
  exact ctx.lt r.lt c l

end LimitProjection

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ pack_over (bd : Space E θ W K) (f i : M.Domain) :
    ∃ m, M.mem m K ∧ Picture E θ W m (fun a x => Rd_entry_d a x f)
      (PanelPoint_d R i f) (PanelImage_d D U V H R i f) := by
  let I := pairs Z
  obtainₛ G, gl, l := ⟪a, x ∈ W | rd_entry0_sat_l(a,x,f)⟫ using I
  obtainₛ P, gp, p := ⟪z, v ∈ W | ∃ a u, kpair_sat_l(z,a,u) ∧ PanelPoint_d(R,i,f,a,u,v)⟫ using I
  obtainₛ T, gt, t := ⟪z, g ∈ W | ∃ a b e, Rd_triple_d(z,a,b,e) ∧
    PanelImage_d(D,U,V,H,R,i,f,a,b,e,g)⟫ using I
  exact bd.plot Z ctx.target _ _ _ ⟨G,gl.1,l⟩ ⟨P,gp.1,p⟩ ⟨T,gt.1,t⟩

theoremₛ over_map (bd : Space E θ W K) (h : Map_d V i H f) :
    ∃ m, M.mem m K ∧ PanelOver_d D U V H R E i f m := by
  obtain ⟨m,mk,o⟩ := ctx.pack_over bd f i
  refine ⟨m,mk,?_,?_,?_⟩
  · intro a x r y
    have at₀ := ctx.former_mem ⟨_,h,r⟩
    exact (o.level _ _ at₀).trans ⟨And.right,fun t => ⟨bd.level _ (ctx.terminal ⟨_,h,t⟩),t⟩⟩
  · intro a x u v r l
    have at₀ := ctx.former_mem ⟨_,h,r⟩
    have xt := ctx.terminal ⟨_,h,r⟩
    apply (o.point _ _ _ at₀ l).trans
    constructor
    · rintro ⟨_,_,t,d⟩
      exact ctx.top.value ctx.hl h t r ▸ d
    intro d
    exact ⟨bd.label _ _ ((ctx.label_iff xt).mpr (ctx.target_label xt d)),x,r,d⟩
  intro a b x y e g r s l
  have bt := ctx.former_mem ⟨_,h,s⟩
  apply (o.image _ _ _ _ bt l).trans
  constructor
  · rintro ⟨_,_,_,t,k,q⟩
    obtain rfl := ctx.top.value ctx.hl h r t
    obtain rfl := ctx.top.value ctx.hl h s k
    exact q
  exact fun t => ⟨bd.arrow _ _ _ (ctx.leg t),x,y,r,s,t⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
