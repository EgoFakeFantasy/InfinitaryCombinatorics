import MorassTwoCarriedOrder
import MorassLastMark

/-! # A single bound for the image of each marked row

It is enough to bound each selected map at some later mark.
Transport the bounding point too. This supplies the room condition
for every label at every row and a single gate per marked source.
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

set_predicate RowBounds_d / morassTwoRowBounds_m (D S R) in M :=
  ⟪∀ i ∈ S, ∃ j ∈ S, ∃ f a, Map_d(R,i,j,f) ∧ Pt_d(D,j,a) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) → Le_d(y,a)⟫

set_predicate Records_d / morassTwoRecords_m (D θ S R T i f) in M :=
  ⟪∀ p x y, Rider_d(D,θ,S,R,i,p) → rd_entry0_sat_l(i,x,p) →
    rd_entry0_sat_l(p,y,T) → rd_entry0_sat_l(x,y,f)⟫

theoremₛ Rider_d.shadow (p₀ : Rider_d D θ S R i p) (ctx : Transport Z D θ S R)
    (q₀ : Rider_d D θ S R i q) (ix : Rd_entry_d i x p) (iy : Rd_entry_d i y q)
    (le : Le_d x y) : Shadow_d D p q i x := by
  rcases le with rfl|l
  · obtain rfl := p₀.unique ctx q₀ ix iy
    exact self_shadow _ ix
  exact (p₀.ray ctx q₀ ix iy l).shadow

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ room_at_marks (bounds : RowBounds_d D S R) (c : Carriers_d D θ S R P) :
    Room_d D θ P := by
  intro p mp l v lv
  obtain ⟨i,h⟩ := (c _).mp mp
  obtain ⟨k,ks,ik,lk⟩ := ctx.high (ctx.sub _ h.2.1) (h.1.idx lv)
  have kt := ctx.sub _ ks
  obtain ⟨x,kx⟩ := h.1.get kt
  obtain ⟨j,js,f,a,r,pt,le⟩ := bounds _ ks
  have jt := ctx.sub _ js
  obtain ⟨q,t,ja⟩ := ctx.carried js pt
  obtain ⟨z,jz⟩ := h.1.get jt
  have u := h.later ctx ks ik
  have xz := u.2.2 _ js _ _ _ r kx jz
  have sh := (u.later ctx js r.1).shadow ctx t jz ja (le _ _ xz)
  obtain ⟨_,g,vx⟩ := h.1.edge lk lv kx
  have m := ctx.leg ks js r
  obtain ⟨w,b,e⟩ := ctx.compose jt g m
  refine ⟨j,jt,q,(c q).mpr ⟨j,t⟩,a,z,w,ja,sh,b,e _ _ _ vx xz,?_⟩
  intro y u' yu
  obtain ⟨_,_,d⟩ := ctx.mid jt g m b e yu
  exact le _ _ d

theoremₛ record_gate (bounds : RowBounds_d D S R) (c : Carriers_d D θ S R P)
    (num : Numbered Z D θ P T w) (is' : M.mem i S) :
    ∃ f, Gate_d D θ P T w i f ∧ Records_d D θ S R T i f := by
  obtain ⟨j,js,g,a,r,pt,le⟩ := bounds _ is'
  obtain ⟨q,t,ja⟩ := ctx.carried js pt
  obtain ⟨f,u⟩ := num.read_map ((c q).mpr ⟨j,t⟩) ja (ctx.leg is' js r) le
  refine ⟨f,u.gate,?_⟩
  intro p x y h ix py
  obtain ⟨z,jz⟩ := h.1.get (ctx.sub _ js)
  have xz := h.2.2 _ js _ _ _ r ix jz
  exact u.val num ⟨z,p,xz,(h.later ctx js r.1).shadow ctx t jz ja (le _ _ xz),py⟩

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo
