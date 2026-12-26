import MorassTwoPanelCut

/-! # A late common factor of two projected maps

First factor both maps at a common stage beyond the requested
lower bound, then use ordinary directedness at that stage. This
takes place before the upper limit maps have been defined.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ chain_product (p : Map_d V i n a) (q : Map_d V n j b)
    (r : Map_d V j H c) (pq : Map_d V i j e) (v : Product_d a b e)
    (w : Product_d b c d) (u : Product_d a d f) : Product_d e c f := by
  intro x y z t s
  obtain ⟨_,h,k⟩ := ctx.top.mid (ctx.top.down ctx.hl r.1) p q pq v t
  exact u _ _ _ h (w _ _ _ k s)

theoremₛ factor_above (o₀ : M.mem o H) (s : Map_d V i H f) (t : Map_d V j H g) :
    ∃ k, M.mem k H ∧ M.mem o k ∧ ∃ h u v, Map_d V k H h ∧
      Map_d V i k u ∧ Map_d V j k v ∧ Product_d u h f ∧ Product_d v h g := by
  obtain ⟨_,mh,im,jm⟩ := higher Z ctx.lim s.1 t.1
  obtain ⟨n,nh,mn,on'⟩ := higher Z ctx.lim mh o₀
  have inn := (ctx.ord.mem nh).transitive _ mn _ im
  have jn := (ctx.ord.mem nh).transitive _ mn _ jm
  obtain ⟨_,_,p,r,l⟩ := ctx.top.factor ctx.hl inn nh s
  obtain ⟨_,_,q,w,a₀⟩ := ctx.top.factor ctx.hl jn nh t
  obtain ⟨_,c⟩ := ctx.last
  obtain ⟨k,kh,nk,_,_,h,b,d,ck,hh,bb,dd,rb,wd⟩ :=
    (ctx.top.row ctx.hl c).directed ctx.lim nh
      (ctx.top.entry ctx.hl c r) (ctx.top.entry ctx.hl c w)
  have kn := ctx.top.down ctx.hl kh
  have l₁ : Map_d V n k b := ⟨nk,_,_,ck,bb⟩
  have l₂ : Map_d V n k d := ⟨nk,_,_,ck,dd⟩
  have a₁ : Map_d V k H h := ⟨kh,_,_,c,hh⟩
  obtain ⟨u,iu,v₁⟩ := ctx.top.compose kn p l₁
  obtain ⟨v,jv,v₂⟩ := ctx.top.compose kn q l₂
  exact ⟨k,kh,(ctx.ord.mem kh).transitive _ nk _ on',h,u,v,a₁,iu,jv,
    ctx.chain_product p l₁ a₁ iu v₁ rb l,ctx.chain_product q l₂ a₁ jv v₂ wd a₀⟩

theoremₛ read_leg (jh : M.mem j H) (t : Map_d V i j f) :
    ∃ m, Leg_d U i j m ∧ ∀ a b, Rd_entry_d a b f → Level_d m a b := by
  obtain ⟨_,_,c⟩ := ctx.up.1.cell (ctx.ord.transitive _ jh _ t.1)
  obtain ⟨_,_,d⟩ := ctx.up.1.cell jh
  obtain ⟨_,l,r⟩ := (ctx.view.2.2 _ jh _ t.1 _ _ _ _ c d _).mp t
  exact ⟨_,l,fun _ _ => r.level⟩

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
