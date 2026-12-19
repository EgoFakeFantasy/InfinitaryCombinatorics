import MorassLayerBounds

/-! # Two-way transfer of the layer bounds

Visibility of the actual bounds prevents a bounded family from
becoming cofinal at an intermediate seed.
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

theoremₛ Horizon_d.factor (hz : Horizon_d (pairs Z) ω κ β X)
    (win : SpanChart Z ω T A κ β U L X P S j i δ) (cp : Copies_d j Y Q) :
    Horizon_d (pairs Z) ω κ β Y ↔ Horizon_d (pairs Z) ω i δ Q := by
  have c := win.chart
  constructor
  · intro h
    constructor
    · intro z zd zq
      obtain ⟨t,ty,f⟩ := cp.2 _ zq
      obtain ⟨η,hb,hy,th,sm⟩ := h.1 _ ((win.tr.2 _ _ f).mpr zd) ty
      obtain ⟨ξ,xq,g⟩ := cp.1 _ hy
      exact ⟨ξ,(win.tr.2 _ _ g).mp hb,xq,(c.mem f g).mp th,(win.small hz.1 hb g).mp sm⟩
    intro γ gd gq ig
    obtain ⟨α,ay,e⟩ := cp.2 _ gq
    have ab := (win.tr.2 _ _ e).mpr gd
    have ka := (c.mem win.ki e).mpr ig
    have bnd := h.2 _ ab ay ka
    constructor
    · intro d dg dq up
      obtain ⟨b,by',f⟩ := cp.2 _ dq
      have ba := (c.mem f e).mpr dg
      obtain ⟨η,ha,hy,bh,sm⟩ := bnd.1 _ ba by' ((win.higher hz ab ka e ba f).mpr up)
      obtain ⟨ξ,xq,g⟩ := cp.1 _ hy
      exact ⟨ξ,(c.mem g e).mp ha,xq,(c.mem f g).mp bh,
        (win.small hz.1 (win.bo.transitive _ ab _ ha) g).mp sm⟩
    intro no
    obtain ⟨b,ba,by',bd⟩ := bnd.2 (fun u => no ((win.label hz ab e).mp u))
    obtain ⟨d,dq,f⟩ := cp.1 _ by'
    exact ⟨d,(c.mem f e).mp ba,dq,fun u => bd ((win.higher hz ab ka e ba f).mpr u)⟩
  intro h
  constructor
  · intro t tb ty
    obtain ⟨z,zq,f⟩ := cp.1 _ ty
    obtain ⟨ξ,xd,xq,zx,sm⟩ := h.1 _ ((win.tr.2 _ _ f).mp tb) zq
    obtain ⟨η,hy,g⟩ := cp.2 _ xq
    have hb := (win.tr.2 _ _ g).mpr xd
    exact ⟨η,hb,hy,(c.mem f g).mpr zx,(win.small hz.1 hb g).mpr sm⟩
  intro α ab ay ka
  obtain ⟨γ,gq,e⟩ := cp.1 _ ay
  have bnd := h.2 _ ((win.tr.2 _ _ e).mp ab) gq ((c.mem win.ki e).mp ka)
  constructor
  · intro b ba by' up
    obtain ⟨d,dq,f⟩ := cp.1 _ by'
    obtain ⟨ξ,xg,xq,dx,sm⟩ := bnd.1 _ ((c.mem f e).mp ba) dq ((win.higher hz ab ka e ba f).mp up)
    obtain ⟨η,hy,g⟩ := cp.2 _ xq
    have ha := (c.mem g e).mpr xg
    exact ⟨η,ha,hy,(c.mem f g).mpr dx,
      (win.small hz.1 (win.bo.transitive _ ab _ ha) g).mpr sm⟩
  intro no
  obtain ⟨d,dg,dq,bd⟩ := bnd.2 (fun u => no ((win.label hz ab e).mpr u))
  obtain ⟨b,by',f⟩ := cp.2 _ dq
  have ba := (c.mem f e).mpr dg
  exact ⟨b,ba,by',fun u => bd ((win.higher hz ab ka e ba f).mp u)⟩

end InfinitaryCombinatorics.Jensen.Morass
