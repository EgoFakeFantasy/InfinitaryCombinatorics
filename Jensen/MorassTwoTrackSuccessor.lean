import MorassTwoTrackAdvance

/-! # Successor steps after an arbitrary history

Extend the last tower by the least outstanding gap. Composition with
its comparison arrow gives all the maps required by the earlier records.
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

theoremₛ EntranceRun.successor (ctx : EntranceRun Z κ D U j a i X s P H)
    (base : Base Z ω κ) (jh : M.mem j H) (hk : M.SuccessorOf H k) :
    ∃ F V c v, TrackExtension Z κ j i X P H F V c v := by
  have kh := hk.predecessor_mem
  have jk := (Le_d.pred Z hk).mp jh
  obtain ⟨E,T,b,t,p,top,_,active,past⟩ := ctx.state _ kh
  obtain ⟨⟨_,u⟩,two,labels,leg,safe,more⟩ := active jk
  obtain ⟨N,L,src,_⟩ := top.top u
  have eq : L = H := src.2.2.2.2.2.1.eq Z.1 hk
  subst L
  obtain ⟨G,_,gh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.seq.1
  obtain ⟨F,K,V,c,v,g,d,copies,move,w,m⟩ := src.grow_gap base leg labels safe more two gh
  refine ⟨F,V,c,v,⟨K,G,d⟩,?_,w⟩
  intro l lh A B x r q
  have lk := (Le_d.pred Z hk).mp lh
  refine ⟨(ctx.previous q p lk kh).compose copies top lk,?_⟩
  intro jl
  rcases lk with rfl|lk
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := q.eq p ctx.seq
    exact ⟨fun _ => move,g,m⟩
  refine ⟨fun hl => (((Le_d.pred Z hl).mp kh).not_lt Z (ctx.seq.1.mem lh) lk).elim,?_⟩
  obtain ⟨_,cmp⟩ := ((past _ lk _ _ _ _ q).2 jl).2
  have cp := (copies.copies src).1
  have bn := src.2.1.predecessor_mem
  have old := (src.upper base.ord).low
  have prev := (growingMap_iff.mp cmp).copy cp old.ord bn
  have last := growingMap_iff.mp m
  have st := (d.upper base.ord).low
  have ck := d.2.1.predecessor_mem
  obtain ⟨_,h,pr⟩ := st.compose ck prev.leg last.leg
  have labs : EntranceLabels_d F i X := fun _ e =>
    (show LowerCopy Z E F N from ⟨old.ord,cp⟩).label (old.down bn leg.1) (labels _ e)
  exact ⟨_,growingMap_iff.mpr (prev.compose last st ck labs more h pr)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
