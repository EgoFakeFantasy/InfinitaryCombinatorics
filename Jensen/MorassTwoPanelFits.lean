import MorassTwoPanelFactors

/-! # The ordinary factorization lifts to all three actions

Factor the entire level map once. The same intermediate leg
then handles all points and all arrow graphs on the cut.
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


namespace PanelCut
variable (ctx : PanelCut Z D N U V H L θ R E i f m a x)
variable (dest : PanelCut Z D N U V H L θ R E j g n b y)
include ctx dest

theoremₛ fits (u₀ : Map_d V i j t) (prod : Product_d t g f) (xy : Le_d x y) :
    ∃ l, Leg_d U i j l ∧ Fits_d E a b m n l := by
  obtain ⟨c,ac,cx⟩ := ctx.top.mid ctx.hl u₀ dest.ordinary ctx.ordinary prod ctx.hit
  have cb : Le_d c b := by
    rcases xy with rfl|xy
    · exact .inl (ctx.top.uniq ctx.hl (dest.edge cx) (dest.edge dest.hit))
    exact .inr ((ctx.top.strict ctx.hl dest.ordinary cx dest.hit).mpr xy)
  obtain ⟨l,leg,lev⟩ := ctx.read_leg dest.ordinary.1 u₀
  obtain ⟨_,_,ci,ai⟩ := ctx.early (ctx.edge ctx.hit)
  obtain ⟨_,_,cj,_⟩ := ctx.early (dest.edge dest.hit)
  have em := ((ctx.old_upper.row dest.ordinary.1 cj).map ci leg).cut
    (ctx.up.ord ctx.ordinary.1 ci) (.inr ai) (lev _ _ ac)
  have within {r v} (ra : Le_d r a) (h : Level_d l r v) : Le_d v b :=
    (em.le ra h).trans cb dest.oa
  have mid {r v z} (ra : Le_d r a) (h : Level_d l r v) (e : Rd_entry_d r z f) :
      Rd_entry_d v z g := by
    obtain ⟨_,p,q⟩ := ctx.top.mid ctx.hl u₀ dest.ordinary ctx.ordinary prod e
    exact em.level_eq ra (lev _ _ p) h ▸ q
  refine ⟨l,leg,⟨c,cb,lev _ _ ac⟩,?_,?_,?_⟩
  · intro r v z ra h k
    obtain ⟨_,_,d⟩ := ctx.segment ra
    have t₀ := mid ra h d
    exact (ctx.level ra).mpr (ctx.top.value ctx.hl dest.ordinary t₀
      ((dest.level (within ra h)).mp k) ▸ d)
  · intro r v p q w ra d h k s
    obtain ⟨_,_,t₀⟩ := ctx.segment ra
    have e := mid ra h t₀
    have z := (dest.points e (em.label ra h d k)).mp s
    have d₀ := (ctx.previous_label (ctx.former (ctx.edge t₀))).mp d
    obtain ⟨_,p₀⟩ := ctx.point (ctx.edge t₀) d₀
    have p₁ := ctx.follow (ctx.edge t₀) (dest.edge e) leg h p₀ k
    exact (ctx.points t₀ d).mpr (ctx.value (ctx.terminal (dest.edge e)) p₁ z ▸ p₀)
  intro r s u v e q w sa d h k p t₀
  obtain ⟨_,_,r₀⟩ := ctx.segment (.inr (sa.below ctx.oa d.1))
  obtain ⟨_,_,s₀⟩ := ctx.segment sa
  have r₁ := mid (.inr (sa.below ctx.oa d.1)) h r₀
  have s₁ := mid sa k s₀
  have destGraph := (dest.images r₁ s₁ (em.leg sa h k d p)).mp t₀
  have d₀ := (ctx.previous_leg (ctx.former (ctx.edge s₀))).mp d
  obtain ⟨_,w₀⟩ := ctx.graph (i := i) (a := r) (b := s) (e := e)
    ⟨⟨_,ctx.ordinary,r₀,s₀⟩,d₀⟩
  have w₁ := ctx.preserve w₀ destGraph.src ⟨l,leg,h,k,p⟩
  exact (ctx.images r₀ s₀ d).mpr (ctx.graph_eq w₁ destGraph ▸ w₀)

end PanelCut

end InfinitaryCombinatorics.Jensen.MorassTwo
