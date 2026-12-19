import MorassComparisonPaths

/-! # Reading two labels along one realized comparison

At the two marked coordinates use the same old arrow from cancellation.
Factor it to obtain the rectangle at an arbitrary later row. This also
compares paths on rows not used by the position table.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate JointNode_d / jointNode_m (G h t y) in M :=
  ⟪∃ i ∈ h, ∃ f x a, Recorded_d(G,i,h,f) ∧ rd_entry0_sat_l(x,y,f) ∧
    a ∈ x ∧ rd_entry0_sat_l(a,t,f)⟫

set_predicate NodeLine_d / nodeLine_m (G h u) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(u) ∧ (∃ x, x ∈ u) ∧
    ∀ y ∈ u, CofinalNode_d(G,h,y) ∧ ∀ t ∈ y, JointNode_d(G,h,t,y)⟫

namespace Prepared_d
variable (prep : Prepared_d G D h S)
include prep

theoremₛ ray (ctx : Stage Z D h) (c : CofinalNode_d G h y)
    (p₀ : Thread_d G D h S t p) (q₀ : Thread_d G D h S y q)
    (ih : M.mem i h) (m : Recorded_d G i h f) (xy : Rd_entry_d x y f)
    (ax : M.mem a x) (at' : Rd_entry_d a t f)
    (u₀ : Located_d S i a k u) (v₀ : Located_d S i x k v) :
    Ray_d D p q k u v := by
  have hp := p₀.1
  have hq := q₀.1
  refine ⟨p₀.2 _ _ ⟨i,ih,a,⟨_,m,at'⟩,u₀⟩,q₀.2 _ _ ⟨i,ih,x,⟨_,m,xy⟩,v₀⟩,
    (prep.1.order ih u₀ v₀).1.mp ax,?_⟩
  intro l b d kl lb ld
  obtain ⟨n,w,ln,j,jh,z,⟨g,e,zy⟩,zw⟩ := prep.later c ctx.ord (hp.idx lb)
  have nh := (prep.1.place jh zw).1
  have ij := (prep.1.rows ih jh v₀ zw).1.mpr (ctx.earlier nh ln kl)
  obtain ⟨r,mr,xz,follow⟩ := prep.2.1 _ ih _ jh ij _ _ _ _ _ m e xy zy
  obtain ⟨b',ab,b't⟩ := follow _ ax _ at'
  obtain ⟨s,ms,vw,hit⟩ := prep.2.2.1 _ ih _ jh ij _ _ _ _ _ _ _ mr xz v₀ zw
  obtain ⟨d',w',ud⟩ := hit _ ax _ _ ab u₀
  have nd := p₀.2 _ _ ⟨j,jh,b',⟨g,e,b't⟩,w'⟩
  have nw := q₀.2 _ _ ⟨j,jh,z,⟨g,e,zy⟩,zw⟩
  obtain ⟨_,_,s₀,s₁⟩ := ctx.rect_chain nh kl ln
    (show Rect_d D k u v n d' w from ⟨s,ms,ud,vw⟩)
  obtain rfl := ctx.uniq nh s₁.left (hp.edge ln lb nd)
  obtain rfl := ctx.uniq nh s₁.right (hq.edge ln ld nw)
  exact s₀

theoremₛ below (ctx : Stage Z D h) (c : CofinalNode_d G h y)
    (p₀ : Thread_d G D h S t p) (q₀ : Thread_d G D h S y q)
    (b : JointNode_d G h t y) : Below_d D p q := by
  obtain ⟨i,ih,f,x,a,m,xy,ax,at'⟩ := b
  obtain ⟨k,u,u₀⟩ := prep.2.2.2 _ ih _ _ ⟨f,m,at'⟩
  obtain ⟨l,v,v₀⟩ := prep.2.2.2 _ ih _ _ ⟨f,m,xy⟩
  obtain rfl := (prep.1.rows ih ih u₀ v₀).2.mp rfl
  exact (prep.ray ctx c p₀ q₀ ih m xy ax at' u₀ v₀).below

end Prepared_d

end InfinitaryCombinatorics.Jensen.Morass
