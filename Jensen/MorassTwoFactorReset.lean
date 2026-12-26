import MorassTwoPanelLaw
import MorassTwoPauses

/-! # Factoring a projected map past a reset

Here resets are in the ordinary diagram of levels. We use a
second terminal map fixing a single old value. In a common tail
its value is fixed through every intermediate stage, so the
factor at a later reset has to be the inclusion.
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


set_predicate ResetsAt_d / morassTwoResetsAt_m (V H) in M :=
  ⟪∀ i ∈ H, ∃ k ∈ H, i ∈ k ∧ ∃ r ∈ H, Reset_d(V,k,r)⟫

set_predicate ViaReset_d / morassTwoViaReset_m (V H i f k r p q) in M :=
  ⟪Reset_d(V,k,r) ∧ Map_d(V,i,k,p) ∧ Map_d(V,r,H,q) ∧ Product_d(p,q,f)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ fixed_factor (u : Map_d V i j p) (v : Map_d V j H q) (m : Map_d V i H f)
    (a₀ : Product_d p q f) (e₀ : Rd_entry_d z z f) :
    Rd_entry_d z z p ∧ Rd_entry_d z z q := by
  obtain ⟨_,_,c,l⟩ := (ctx.top.bounds ctx.hl m e₀).1
  have inc := Initial.inclusions ctx.top
  obtain ⟨_,a,t⟩ := ctx.top.fixed_map inc (ctx.top.down ctx.hl v.1) u.1 c
  obtain ⟨_,_,d,h⟩ := (ctx.top.bounds (ctx.top.down ctx.hl v.1) a (t _ l)).2
  obtain ⟨_,b,w⟩ := ctx.top.fixed_map inc ctx.hl v.1 d
  obtain ⟨_,g,y⟩ := ctx.top.mid ctx.hl u v m a₀ e₀
  obtain rfl := ctx.top.uniq ctx.hl ⟨_,v,y⟩ ⟨_,b,w _ h⟩
  exact ⟨g,y⟩

theoremₛ fixed_tail (m : Map_d V i H f) :
    ∃ n a b z, Map_d V i n a ∧ Map_d V n H b ∧ Product_d a b f ∧ Rd_entry_d z z b := by
  have ih := ctx.top.down ctx.hl m.1
  obtain ⟨_,_,c⟩ := ctx.top.cell ih
  obtain ⟨z,l⟩ := (ctx.top.row ih c).2.1
  obtain ⟨_,v,t⟩ := ctx.top.fixed_map (Initial.inclusions ctx.top) ctx.hl m.1 c
  obtain ⟨n,_,_,b,a,_,h,p,q,d,e⟩ := ctx.factor_above m.1 m v
  exact ⟨n,a,b,z,p,h,d,(ctx.fixed_factor q h v e (t _ l)).2⟩

theoremₛ factor_reset (resets : ResetsAt_d V H) (m : Map_d V i H f) :
    ∃ k r p q, ViaReset_d V H i f k r p q := by
  obtain ⟨n,a,b,z,ia,h,u,e₀⟩ := ctx.fixed_tail m
  obtain ⟨k,kh,nk,r,rh,zr⟩ := resets _ h.1
  obtain ⟨_,_,b₀,h₀,v₀⟩ := ctx.top.factor ctx.hl nk kh h
  have e₁ := (ctx.fixed_factor b₀ h₀ h v₀ e₀).2
  obtain ⟨_,q,d,l,v⟩ := ctx.top.factor ctx.hl zr.1.predecessor_mem rh h₀
  have t := (ctx.fixed_factor d l h₀ v e₁).1
  obtain ⟨p,u₀,w⟩ := ctx.top.compose (ctx.top.down ctx.hl kh) ia b₀
  have u₁ := ctx.chain_product ia b₀ h₀ u₀ w v₀ u
  refine ⟨k,r,p,q,zr,u₀,l,?_⟩
  obtain ⟨_,_,_,c,pause⟩ := zr
  intro x y a₁ xy y₁
  have s := ctx.top.point (ctx.top.down ctx.hl kh) c
    (ctx.top.bounds (ctx.top.down ctx.hl kh) u₀ xy).2
  exact u₁ _ _ _ xy (v _ _ _ (pause _ _ d t _ s) y₁)

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
