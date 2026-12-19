import MorassReadTable

/-! # Joint coverage and the terminal line

Once the endpoint is visited cofinally often, any specified earlier
point is covered on one of the very same maps. This works in the lower
rows and on the entire successor cardinal at the top.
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

namespace Network
variable (net : Network Z ω κ θ d T A D G)
include net

theoremₛ joint (b : RankAt_d D h β y) (co : CofinalNode_d G h y)
    (ty : M.mem t y) : JointNode_d G h t y := by
  have r := net.raw b.selected
  have hl := r.1.2.1
  obtain ⟨α,ab,u⟩ := b.earlier ty
  have often := (net.cofinal_iff b).mp co
  obtain ⟨_,_,_,_,_,_,_,_,v,_⟩ := often _ (net.wh r)
  obtain ⟨U,L,B,W,E,s,p,l,d',_⟩ := v.2
  have src := (net.arc.good l.1).toBasis.cut l.2.2.2.1.1
  obtain ⟨a,ah,_,k,m⟩ := src.initial_point hl d'.1.2 (l.2.1 _ ab)
  obtain ⟨i,ih,ai,δ,n,_,il,X,x,q⟩ := often a ah
  have g := ((crossing_iff net.arc.hierarchy l d').mp x).2.1
  have ax := k.seed_mono g ((hl.1.mem ih).transitive _ ai) _ m
  obtain ⟨z,e⟩ := net.rank n
  have tr : Track_d (pairs Z) ω A D i δ z h β y X := ⟨e,b,ih,il,x,q⟩
  obtain ⟨f,mf,zy,j⟩ := net.record tr
  obtain ⟨w,wz,pair⟩ := tr.forward net.toSelection u ab ax
  exact ⟨i,ih,f,z,w,mf,zy,wz,(j _ _).mpr pair⟩

theoremₛ cofinal_before (w' : RowWidth_d D h w) (yw : M.mem y w)
    (ty : M.mem t y) : CofinalNode_d G h t := by
  obtain ⟨_,b⟩ := w'.at_rank yw
  obtain ⟨_,ab,u⟩ := b.earlier ty
  exact (net.cofinal_iff u).mpr (net.before b.selected ab (net.raw u.selected).sm)

theoremₛ terminal : NodeLine_d G κ θ := by
  refine ⟨net.ht.1,⟨κ,net.sm.1⟩,?_⟩
  intro y yt
  obtain ⟨β,b⟩ := net.top_width.at_rank yt
  have r := net.raw b.selected
  have co := (net.cofinal_iff b).mpr (net.top_often r.2.1 r.sm)
  exact ⟨co,fun _ m => net.joint b co m⟩

end Network

theoremₛ network (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ d T A D G, Network Z ω κ θ d T A D G := by
  obtain ⟨d,T,A,data⟩ := label_space base ht all
  obtain ⟨D,sel⟩ := data.select
  have ctx : Selection Z ω κ θ d T A D := ⟨data,sel⟩
  obtain ⟨G,g⟩ := ctx.table
  exact ⟨d,T,A,D,G,ctx,g⟩

end InfinitaryCombinatorics.Jensen.Morass
