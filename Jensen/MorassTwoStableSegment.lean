import MorassTwoFrozenGaps

/-! # Capturing an initial segment at one mark

A path below a transported path either comes from the same mark
or eventually stays fixed. Below a fixed point, agreement with
the inclusion pulls the entire initial segment back to that mark.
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

theoremₛ frozen (freeze : FrozenGaps_d S R) (hq : Path_d D θ q)
    (qp : Below_d D q p) (miss : ¬ Rider_d D θ S R i q) :
    ∃ j y, Rider_d D θ S R j q ∧ ConstantTail_d S q j y := by
  obtain ⟨j,js,ij,r,y,z,t⟩ := p₀.under ctx hq qp
  obtain ⟨u₀,f⟩ := ctx.pick p₀.2.1 js ij
  obtain ⟨_,ix⟩ := p₀.1.get (ctx.sub _ p₀.2.1)
  have xz := p₀.2.2 _ js _ _ _ f ix t.2.1
  have skip : ¬ ∃ u, Rd_entry_d u y u₀ := by
    rintro ⟨_,h⟩
    exact miss (r.pull ctx p₀.2.1 f t.1 h)
  refine ⟨j,y,r,t.1,?_⟩
  intro k ks jk
  obtain ⟨_,g⟩ := ctx.pick js ks jk
  obtain ⟨_,kz⟩ := hq.get (ctx.sub _ ks)
  have yy := freeze _ p₀.2.1 _ js _ ks _ _ f g _ _ xz _ t.lt skip
  exact ctx.value (ctx.sub _ ks) (ctx.leg js ks g) (r.2.2 _ ks _ _ _ g t.1 kz) yy ▸ kz

theoremₛ captures (tail : ConstantTail_d S p i x) (hq : Path_d D θ q) (qp : Below_d D q p) :
    Rider_d D θ S R i q := by
  obtain ⟨j,js,ij,r,y,z,t⟩ := p₀.under ctx hq qp
  obtain rfl := p₀.1.eq t.2.1 (tail.2 _ js ij)
  have jt := ctx.sub _ js
  have it := ctx.sub _ p₀.2.1
  obtain ⟨_,_,c⟩ := ctx.cell it
  have xu := ctx.point it c (p₀.1.point tail.1)
  obtain ⟨_,f,fix⟩ := ctx.fixed_map (Initial.inclusions ctx.toStage) jt ij c
  obtain ⟨_,g⟩ := ctx.pick p₀.2.1 js ij
  have xx := p₀.2.2 _ js _ _ _ g tail.1 t.2.1
  have same := ctx.agree jt f (ctx.leg p₀.2.1 js g) (fix _ xu) xx
  have yu := (ctx.row it c).1.transitive _ xu _ t.lt
  exact r.pull ctx p₀.2.1 g t.1 (same.2 _ t.lt _ (fix _ yu))

end Rider_d

end InfinitaryCombinatorics.Jensen.MorassTwo
