import MorassTwoCarried

/-! # Comparing paths from one marked row

A pair of transported labels follows the same horizontal maps.
Factoring at an arbitrary intermediate row gives a ray in the full
diagram, including at rows outside the cofinal set.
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

namespace Rider_d
variable (p₀ : Rider_d D θ S R i p) (ctx : Transport Z D θ S R)
include p₀ ctx

theoremₛ later (js : M.mem j S) (ij : M.mem i j) : Rider_d D θ S R j p := by
  refine ⟨p₀.1,js,?_⟩
  intro k ks f y z r jy kz
  have ik := (ctx.ord.mem (ctx.sub _ ks)).transitive _ r.1 _ ij
  obtain ⟨_,ix⟩ := p₀.1.get (ctx.sub _ p₀.2.1)
  obtain ⟨_,u⟩ := ctx.pick p₀.2.1 js ij
  obtain ⟨_,v⟩ := ctx.pick p₀.2.1 ks ik
  obtain ⟨_,d,e⟩ := ctx.mid (ctx.sub _ ks) (ctx.leg p₀.2.1 js u) (ctx.leg js ks r)
    (ctx.leg p₀.2.1 ks v) (ctx.comp p₀.2.1 js ks u r v) (p₀.2.2 _ ks _ _ _ v ix kz)
  obtain rfl := ctx.value (ctx.sub _ js) (ctx.leg p₀.2.1 js u) d (p₀.2.2 _ js _ _ _ u ix jy)
  exact e

theoremₛ unique (q₀ : Rider_d D θ S R i q) (a : Rd_entry_d i x p) (b : Rd_entry_d i x q) :
    p = q := by
  apply p₀.1.final ctx.toStage q₀.1
  intro l lt
  obtain ⟨j,js,ij,lj⟩ := ctx.high (ctx.sub _ p₀.2.1) lt
  obtain ⟨_,u⟩ := ctx.pick p₀.2.1 js ij
  obtain ⟨y,jy⟩ := p₀.1.get (ctx.sub _ js)
  obtain ⟨_,jz⟩ := q₀.1.get (ctx.sub _ js)
  obtain rfl := ctx.value (ctx.sub _ js) (ctx.leg p₀.2.1 js u)
    (p₀.2.2 _ js _ _ _ u a jy) (q₀.2.2 _ js _ _ _ u b jz)
  exact ⟨j,lj,y,jy,jz⟩

theoremₛ ray (q₀ : Rider_d D θ S R i q) (a : Rd_entry_d i x p) (b : Rd_entry_d i y q)
    (xy : M.mem x y) : Ray_d D p q i x y := by
  refine ⟨a,b,xy,?_⟩
  intro j u v ij ju jv
  obtain ⟨k,ks,jk⟩ := ctx.cofinal _ (p₀.1.idx ju)
  have kt := ctx.sub _ ks
  obtain ⟨_,f⟩ := ctx.pick p₀.2.1 ks (ctx.earlier kt jk ij)
  obtain ⟨_,ke⟩ := p₀.1.get kt
  obtain ⟨_,kd⟩ := q₀.1.get kt
  obtain ⟨_,_,first,last⟩ := ctx.rect_chain kt ij jk
    ⟨_,ctx.leg p₀.2.1 ks f,p₀.2.2 _ ks _ _ _ f a ke,q₀.2.2 _ ks _ _ _ f b kd⟩
  obtain rfl := ctx.uniq kt last.left (p₀.1.edge jk ju ke)
  obtain rfl := ctx.uniq kt last.right (q₀.1.edge jk jv kd)
  exact first

theoremₛ lower (hp : Path_d D θ q) (r : Ray_d D q p i y x) : Rider_d D θ S R i q := by
  refine ⟨hp,p₀.2.1,?_⟩
  intro j js f u v m iu jv
  obtain rfl := hp.eq iu r.1
  obtain ⟨_,a⟩ := p₀.1.get (ctx.sub _ js)
  exact r.lift ctx.toStage (ctx.sub _ js) m.1 jv a
    (ctx.leg p₀.2.1 js m) (p₀.2.2 _ js _ _ _ m r.2.1 a)

theoremₛ pull (js : M.mem j S) (r : Map_d R j i f)
    (ix : Rd_entry_d i x p) (yx : Rd_entry_d y x f) : Rider_d D θ S R j p := by
  have it := ctx.sub _ p₀.2.1
  have m := ctx.leg js p₀.2.1 r
  obtain ⟨q,h,jy⟩ := ctx.carried js (ctx.bounds it m yx).1
  obtain ⟨z,iz⟩ := h.1.get it
  obtain rfl := ctx.value it m (h.2.2 _ p₀.2.1 _ _ _ r jy iz) yx
  obtain rfl := p₀.unique ctx (h.later ctx p₀.2.1 r.1) ix iz
  exact h

end Rider_d

end InfinitaryCombinatorics.Jensen.MorassTwo
