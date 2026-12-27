import MorassTwoTransport

/-! # The path determined by a transported point

Start with one label at a marked row. Its images at the later
marks form a guide for the ordinary path constructor. This gives
the values at all intermediate rows without any further choices.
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

set_predicate Rider_d / morassTwoRider_m (D θ S R i p) in M :=
  ⟪Path_d(D,θ,p) ∧ i ∈ S ∧ ∀ j ∈ S, ∀ f x y, Map_d(R,i,j,f) →
    rd_entry0_sat_l(i,x,p) → rd_entry0_sat_l(j,y,p) → rd_entry0_sat_l(x,y,f)⟫

set_predicate Carried_d / morassTwoCarried_m (D θ S R p) in M :=
  ⟪∃ i, Rider_d(D,θ,S,R,i,p)⟫

set_predicate FollowsPoint_d / morassTwoFollowsPoint_m (S R i x j y) in M :=
  ⟪j ∈ S ∧ ∃ f, Map_d(R,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ follow (is' : M.mem i S) (pt : Pt_d D i x) (js : M.mem j S) (ij : M.mem i j) :
    ∃ y, FollowsPoint_d S R i x j y := by
  obtain ⟨f,r⟩ := ctx.pick is' js ij
  obtain ⟨y,t⟩ := ctx.get (ctx.sub _ js) (ctx.leg is' js r) pt
  exact ⟨y,js,f,r,t⟩

theoremₛ carried (is' : M.mem i S) (pt : Pt_d D i x) :
    ∃ p, Rider_d D θ S R i p ∧ Rd_entry_d i x p := by
  let I := pairs Z
  obtain ⟨W,b⟩ := path_bound Z D
  obtainₛ U, add := ⟪θ ∪ W⟫
  obtainₛ A, _rel, read := ⟪j, y ∈ U | FollowsPoint_d(S,R,i,x,j,y)⟫ using I
  have graph j y : Rd_entry_d j y A ↔ FollowsPoint_d S R i x j y := by
    refine (read j y).trans ⟨fun p => p.2.2,fun u => ⟨?_,?_,u⟩⟩
    · exact (add _).mpr (.inl (ctx.sub _ u.1))
    obtain ⟨js,_,r,e⟩ := u
    exact (add _).mpr (.inr (b _ _ (ctx.bounds (ctx.sub _ js) (ctx.leg is' js r) e).2))
  have guide : Guide Z D θ A := by
    refine ⟨ctx.toStage,?_,?_,?_⟩
    · intro j y e
      obtain ⟨js,_,r,t⟩ := (graph _ _).mp e
      exact ⟨ctx.sub _ js,(ctx.bounds (ctx.sub _ js) (ctx.leg is' js r) t).2⟩
    · intro l lt
      obtain ⟨j,js,ij,lj⟩ := ctx.high (ctx.sub _ is') lt
      obtain ⟨y,d⟩ := ctx.follow is' pt js ij
      exact ⟨j,lj,y,(graph _ _).mpr d⟩
    intro j y k z jk a c
    obtain ⟨js,_,f,xy⟩ := (graph _ _).mp a
    obtain ⟨ks,_,g,xz⟩ := (graph _ _).mp c
    obtain ⟨_,u⟩ := ctx.pick js ks jk
    obtain ⟨t,v,w⟩ := ctx.mid (ctx.sub _ ks) (ctx.leg is' js f) (ctx.leg js ks u)
      (ctx.leg is' ks g) (ctx.comp is' js ks f u g) xz
    obtain rfl := ctx.value (ctx.sub _ js) (ctx.leg is' js f) v xy
    exact ⟨_,ctx.leg js ks u,w⟩
  obtain ⟨p,hp,hit⟩ := guide.path
  have ix : Rd_entry_d i x p := by
    obtain ⟨j,js,ij⟩ := ctx.cofinal _ (ctx.sub _ is')
    obtain ⟨_,d⟩ := ctx.follow is' pt js ij
    have jy := hit _ _ ((graph _ _).mpr d)
    obtain ⟨_,_,f,e⟩ := d
    obtain ⟨_,a⟩ := hp.get (ctx.sub _ is')
    obtain rfl := ctx.uniq (ctx.sub _ js) (hp.edge ij a jy) ⟨_,ctx.leg is' js f,e⟩
    exact a
  refine ⟨p,⟨hp,is',?_⟩,ix⟩
  intro j js f x' y m e d
  obtain rfl := hp.eq e ix
  obtain ⟨z,xz⟩ := ctx.get (ctx.sub _ js) (ctx.leg is' js m) pt
  exact hp.eq (hit _ _ ((graph _ _).mpr ⟨js,f,m,xz⟩)) d ▸ xz

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo
