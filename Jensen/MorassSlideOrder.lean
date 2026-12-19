import MorassSlides

/-! # Order and convexity of straight extensions

From the first coordinate of a slide onward, the usual order of
coordinates is the path order. Every path between the reference
path and the slide already starts at that same row.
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

namespace Slide_d

theoremₛ unique (a : Slide_d D q p i x) (b : Slide_d D q r i x)
    (ctx : Limit Z D h) (hq : Path_d D h q) (hp : Path_d D h p)
    (hr : Path_d D h r) (st : Straighten_d D h) : p = r := by
  apply hp.final ctx.toStage hr
  intro k kh
  obtain ⟨j,jh,ij,kj⟩ := ctx.above (hp.idx a.1) kh
  obtain ⟨f,u⟩ := hq.along st (hp.idx a.1) jh ij
  obtain ⟨y,jy⟩ := hp.get jh
  obtain ⟨z,jz⟩ := hr.get jh
  have yz := ctx.value jh u.map (a.2 _ _ _ jy u) (b.2 _ _ _ jz u)
  exact ⟨j,kj,y,jy,yz.symm ▸ jz⟩

theoremₛ ray (a : Slide_d D q p i x) (b : Slide_d D q r i y)
    (hq : Path_d D h q) (hp : Path_d D h p)
    (st : Straighten_d D h) (xy : M.mem x y) : Ray_d D p r i x y := by
  refine ⟨a.1,b.1,xy,?_⟩
  intro j v w ij jv jw
  obtain ⟨f,u⟩ := hq.along st (hp.idx a.1) (hp.idx jv) ij
  exact ⟨f,u.map,a.2 _ _ _ jv u,b.2 _ _ _ jw u⟩

theoremₛ lower (s : Slide_d D q p i x) (ctx : Stage Z D h)
    (hp : Path_d D h p) (hr : Path_d D h r) (r₀ : Ray_d D r p i y x) : Slide_d D q r i y := by
  refine ⟨r₀.1,?_⟩
  intro j v f jv a
  obtain ⟨w,jw⟩ := hp.get (hr.idx jv)
  exact r₀.lift ctx (hp.idx jw) a.map.1 jv jw a.map (s.2 _ _ _ jw a)

theoremₛ pull (a : Slide_d D q p i x)
    (ctx : Limit Z D h) (hq : Path_d D h q) (hp : Path_d D h p)
    (hr : Path_d D h r) (st : Straighten_d D h)
    (qr : Below_d D q r) (rp : Below_d D r p) :
    ∃ y, M.mem y x ∧ Ray_d D r p i y x := by
  obtain ⟨j,_,_,b⟩ := qr
  obtain ⟨k,_,_,c⟩ := rp
  obtain ⟨l,lh,jl,kl⟩ := ctx.above (hq.idx b.1) (hr.idx c.1)
  obtain ⟨n,nh,il',ln⟩ := ctx.above (hp.idx a.1) lh
  obtain ⟨w,nw⟩ := hq.get nh
  obtain ⟨v,nv⟩ := hr.get nh
  obtain ⟨u,nu⟩ := hp.get nh
  have wv := (b.later ctx.toStage hq hr ((ctx.ord.mem nh).transitive _ ln _ jl) nw nv).lt
  have d := c.later ctx.toStage hr hp ((ctx.ord.mem nh).transitive _ ln _ kl) nv nu
  obtain ⟨f,g⟩ := hq.along st (hp.idx a.1) nh il'
  obtain ⟨_,e⟩ := hq.get (hp.idx a.1)
  have xu := a.2 _ _ _ nu g
  obtain ⟨y,yv⟩ := (g.at_path hq e nw).2 _ _ _ xu wv d.lt
  exact ⟨y,(ctx.strict nh g.map yv xu).mpr d.lt,ctx.pull_ray hr hp d a.1 g.map xu yv⟩

end Slide_d

end InfinitaryCombinatorics.Jensen.Morass
