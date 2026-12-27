import MorassTwoFixedTransport
import MorassTwoArrowGaps

/-! # Exact gaps and straight tails of limit arrows

Pull a proposed missing value back through a later terminal arrow.
This witnesses the gap in the corresponding old map. The same
argument preserves a straight tail above any marked point.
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

namespace CompletedTransport
variable (ctx : CompletedTransport Z D θ S R F J U)
include ctx

theoremₛ through_point (r : Rd_entry_d i f U) (xy : Rd_entry_d x y f) (zy : M.mem z y) :
    ∃ j, M.mem j S ∧ ∃ g h t, Map_d R i j g ∧ Rd_entry_d j h U ∧
      Rd_entry_d t z h ∧ Product_d g h f := by
  obtain ⟨_,_,c,yw⟩ := (ctx.front.bounds ctx.tj (ctx.last r) xy).2
  have zw := (ctx.front.row ctx.tj c).1.transitive _ yw _ zy
  obtain ⟨j,js,ij,_,_,d,e⟩ := ctx.arrows.2.2.2.2 _ ⟨_,_,c,zw⟩ _ (ctx.last r).1
  obtain ⟨_,g⟩ := ctx.pick (ctx.marked r) js ij
  exact ⟨j,js,_,_,_,g,d,e,ctx.arrows.2.2.2.1 _ _ _ _ _ g d r⟩

theoremₛ gap_iff (r : Rd_entry_d i f U) :
    ArrowGap_d f x ↔ ∃ j, M.mem j S ∧ ∃ g, Map_d R i j g ∧ ArrowGap_d g x := by
  have st := ctx.front
  have tj := ctx.tj
  have m := ctx.last r
  constructor
  · rintro ⟨y,xy,z,zy,all⟩
    obtain ⟨j,js,g,h,t,n,u,tz,a⟩ := ctx.through_point r xy zy
    have g₀ := ctx.earlier_map (ctx.marked r) js n
    have h₀ := ctx.last u
    obtain ⟨_,xv,vy⟩ := st.mid tj g₀ h₀ m a xy
    refine ⟨j,js,g,n,_,xv,t,(st.strict tj h₀ tz vy).mpr zy,?_⟩
    intro w wx v wv
    obtain ⟨_,e⟩ := st.get tj h₀ (st.bounds (st.down tj h₀.1) g₀ wv).2
    exact (st.strict tj h₀ e tz).mpr (all _ wx _ (a _ _ _ wv e))
  rintro ⟨j,js,_,n,b⟩
  obtain ⟨_,d⟩ := ctx.arrows.1 _ js
  have jt := st.down tj (ctx.sub _ js)
  obtain ⟨_,_,ci⟩ := st.cell (st.down tj m.1)
  obtain ⟨_,_,cj⟩ := st.cell jt
  obtain ⟨_,_,ct⟩ := st.cell tj
  exact b.lift_first (st.arrow jt ci cj (ctx.earlier_map (ctx.marked r) js n))
    (st.arrow tj cj ct (ctx.last d)) (st.arrow tj ci ct m) (st.row jt cj).1
    (ctx.arrows.2.2.2.1 _ _ _ _ _ n d r)

theoremₛ straight (r : Rd_entry_d i f U) (xy : Rd_entry_d x y f)
    (all : ∀ j, M.mem j S → ∀ g a, Map_d R i j g → Rd_entry_d x a g → Straight_d g a) :
    Straight_d f y := by
  intro l b z lb yz zb
  obtain ⟨j,js,g,h,t,n,u,tz,a⟩ := ctx.through_point r lb zb
  have m := ctx.earlier_map (ctx.marked r) js n
  have d := ctx.last u
  obtain ⟨_,xv,vy⟩ := ctx.front.mid ctx.tj m d (ctx.last r) a xy
  obtain ⟨_,ls,sb⟩ := ctx.front.mid ctx.tj m d (ctx.last r) a lb
  obtain ⟨_,e⟩ := all _ js _ _ n xv _ _ _ ls
    ((ctx.front.strict ctx.tj d vy tz).mpr yz) ((ctx.front.strict ctx.tj d tz sb).mpr zb)
  exact ⟨_,a _ _ _ e tz⟩

end CompletedTransport

end InfinitaryCombinatorics.Jensen.MorassTwo
