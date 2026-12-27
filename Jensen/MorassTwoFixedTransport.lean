import MorassTwoTransportRows

/-! # Fixed points and omissions at the limit

The comparison arrows jointly cover the terminal row on every
tail. A label fixed by all later transports is therefore fixed at
the limit as well. In particular old omissions remain fixed.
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

structure CompletedTransport (Z : M.Models ZF) (D θ S R F J U : M.Domain) : Prop
    extends Transport Z D θ S R where
  front : Stage Z F J
  tj : M.mem θ J
  keep : Copies_d θ D F
  arrows : LimitArrows_d F θ S R U

theoremₛ TransportEnd_d.completed (h : TransportEnd_d κ D θ S R J F U)
    (ctx : Transport Z D θ S R) : CompletedTransport Z D θ S R F J U :=
  ⟨ctx,⟨KP.successor_isOrdinal (ZF.modelsKP Z) ctx.ord h.1.1,h.1.2.1⟩,
    h.1.1.predecessor_mem,h.1.2.2.1,h.2.1⟩

namespace CompletedTransport
variable (ctx : CompletedTransport Z D θ S R F J U)
include ctx

theoremₛ last (r : Rd_entry_d i f U) : Map_d F i θ f :=
  (ctx.arrows.2.1 _ _ r).2

theoremₛ marked (r : Rd_entry_d i f U) : M.mem i S :=
  (ctx.arrows.2.1 _ _ r).1

theoremₛ earlier_map (is' : M.mem i S) (js : M.mem j S) (r : Map_d R i j g) :
    Map_d F i j g := ctx.keep.leg (ctx.sub _ js) (ctx.leg is' js r)

theoremₛ fixed (r : Rd_entry_d i f U) (pt : Pt_d D i x)
    (all : ∀ j, M.mem j S → ∀ g, Map_d R i j g → Rd_entry_d x x g) :
    Rd_entry_d x x f := by
  have it := ctx.sub _ (ctx.marked r)
  obtain ⟨_,_,c,a⟩ := pt
  have d := (ctx.keep _ it _ _).mpr c
  obtain ⟨_,inc,t⟩ := ctx.front.fixed_map (Initial.inclusions ctx.front) ctx.tj it d
  have xt := (ctx.front.bounds ctx.tj inc (t _ a)).2
  obtain ⟨j,js,ij,h,y,jh,yx⟩ := ctx.arrows.2.2.2.2 _ xt _ it
  obtain ⟨_,g⟩ := ctx.pick (ctx.marked r) js ij
  have xx := all _ js _ g
  have jt := ctx.sub _ js
  have jl := ctx.front.down ctx.tj jt
  obtain ⟨_,_,e,b⟩ := (ctx.front.bounds jl (ctx.earlier_map (ctx.marked r) js g) xx).2
  obtain ⟨_,n,s⟩ := ctx.front.fixed_map (Initial.inclusions ctx.front) ctx.tj jt e
  obtain rfl := ctx.front.uniq ctx.tj ⟨_,ctx.last jh,yx⟩ ⟨_,n,s _ b⟩
  exact ctx.arrows.2.2.2.1 _ _ _ _ _ g jh r _ _ _ xx yx

theoremₛ freezes (freeze : FrozenGaps_d S R) (is' : M.mem i S)
    (g₀ : Map_d R i j g) (r : Rd_entry_d j f U) : Freezes_d g f := by
  intro x y xy z zy miss
  have js := ctx.marked r
  have jt := ctx.sub _ js
  obtain ⟨_,_,c,yv⟩ := (ctx.bounds jt (ctx.leg is' js g₀) xy).2
  exact ctx.fixed r ⟨_,_,c,(ctx.row jt c).1.transitive _ yv _ zy⟩
    (fun _ ks _ m => freeze _ is' _ js _ ks _ _ g₀ m _ _ xy _ zy miss)

end CompletedTransport

end InfinitaryCombinatorics.Jensen.MorassTwo
