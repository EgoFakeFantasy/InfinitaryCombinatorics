import MorassWindow

/-! # One restricted seed map for the full lower order

Mostowski uniqueness identifies the restricted graph. The full
schedule is available because the lower carrier was visible in
the original hull.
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

namespace SpanChart
variable (win : SpanChart Z ω T A κ β U L X P S j i δ)
include win

theoremₛ restrict (hb : M.mem η β) (hd : Rd_entry_d η ξ j) (kh : M.mem κ η)
    (v : Layer_d (pairs Z) ω η V N) (b : Level_d A V N D R F) :
    ∃ Q G H W E Y k, Layer_d (pairs Z) ω ξ Q G ∧ Level_d A Q G H W E ∧
      Rd_entry_d V Q j ∧ SeedMap Z ω κ i V D R F X P j Y Q H W E k := by
  have c := win.chart
  have arc := win.arc
  have hw := arc.hw
  obtain ⟨vu,vx,cd,cf⟩ := win.visible hb (c.src hd) v b
  obtain ⟨Q,e⟩ := c.map vx
  obtain ⟨G,v'⟩ := indexed_layer_image c v win.floor e hd
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  have src := arc.good b
  have cb := cd.inter src.base.shut cut
  have cs := cf.inter src.top.shut cut
  obtain ⟨Q',N',H,W,E,t,k,g,_,_,r⟩ :=
    arc.hierarchy.collapse b (Seg_d.refl ..) cut.right cb cs
  obtain ⟨k',g',map⟩ := restrict_iso Z c.iso c.vt e cut
  have dst := arc.good g
  obtain ⟨eQ,ek⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
    r.sy.iso.toMc_map_d g' dst.tr (v'.tr hw)
  subst Q k'
  obtain ⟨_,u⟩ := (arc.read.mp g).2.1
  obtain ⟨_,eq⟩ := u.same v' hw
  subst N'
  have kv := (v.stage hw).2.2.2.sub _ kh
  have ku := src.tr _ kv
  have nat := sub_comp ((win.bo.mem win.kb).transitive _ win.wk) ku
  have a : Chart Z ω V N Y Q' G k :=
    ⟨hw,fun x xw => (cut x).mpr ⟨c.nat _ xw,nat _ xw⟩,
      cut.right,src.tr,dst.tr,src.well,dst.well,r.sy.iso,r.order,r.pull⟩
  obtain ⟨w,z⟩ := (arc.read.mp b).2.2.2
  obtain ⟨l,d⟩ := (arc.read.mp g).2.2.2
  have route : Route Z ω V N Y Q' G k F R E W := ⟨a,z,d,w,l⟩
  have sy : Sync Y Q' k R F W E := ⟨route.full cs,a.iso,src.ord,dst.ord,
    fun {_ _ _ _} a b c d u v => route.cmp a b c d u.aligned v.aligned⟩
  have ky := (cut _).mpr ⟨c.src win.ki,kv⟩
  have iy : M.MemberSubset i Y := fun x xi =>
    (cut x).mpr ⟨c.src (win.fixed _ xi),ku _ (win.seg _ xi)⟩
  exact ⟨_,_,_,_,_,_,_,v',g,e,c.iso,c.vt,cut,
    fun _ _ f => ((map _ _).mp f).2,src.toBasis,dst.toBasis,sy,r.base,cb,cs,ku,
    ky,(map _ _).mpr ⟨ky,win.ki⟩,iy,
    fun _ m => (map _ _).mpr ⟨iy _ m,win.fixed _ m⟩,win.seg⟩

end SpanChart

end InfinitaryCombinatorics.Jensen.Morass
