import MorassTwoCommonRay
import MorassTwoConstantColumns

/-! # New omissions that are fixed thereafter

For a pair of consecutive maps in the directed system, a point
missed below an image of the first map must be fixed by the second.
There is no condition on points above the entire image.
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

set_predicate Freezes_d / morassTwoFreezes_m (f g) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,f) → ∀ z ∈ y,
    (¬ ∃ t, rd_entry0_sat_l(t,z,f)) → rd_entry0_sat_l(z,z,g)⟫

set_predicate FrozenGaps_d / morassTwoFrozenGaps_m (S R) in M :=
  ⟪∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ f g,
    Map_d(R,i,j,f) → Map_d(R,j,k,g) → Freezes_d(f,g)⟫

theoremₛ Rider_d.up_to (p₀ : Rider_d D θ S R i p) (ctx : Transport Z D θ S R)
    (q₀ : Rider_d D θ S R i q) (ip : Rd_entry_d i x p) (iq : Rd_entry_d i y q) :
    UnderPath_d D p q ↔ Le_d x y := by
  obtain ⟨_,_,c⟩ := ctx.cell (ctx.sub _ p₀.2.1)
  have o := (ctx.row (ctx.sub _ p₀.2.1) c).1
  have xu := ctx.point (ctx.sub _ p₀.2.1) c (p₀.1.point ip)
  have yu := ctx.point (ctx.sub _ p₀.2.1) c (q₀.1.point iq)
  constructor
  · rintro (rfl|l)
    · exact .inl (p₀.1.eq ip iq)
    rcases o.compare_eq_l Z.1 xu yu with e|e|e
    · exact .inl e
    · exact .inr e
    exact (ctx.asymm p₀.1 q₀.1 l (q₀.ray ctx p₀ iq ip e).below).elim
  rintro (rfl|l)
  · exact .inl (p₀.unique ctx q₀ ip iq)
  exact .inr (p₀.ray ctx q₀ ip iq l).below

theoremₛ Carried_d.compare (hp : Carried_d D θ S R p) (ctx : Transport Z D θ S R)
    (hq : Carried_d D θ S R q) : p = q ∨ Below_d D p q ∨ Below_d D q p := by
  obtain ⟨_,a⟩ := hp
  obtain ⟨_,b⟩ := hq
  obtain ⟨k,ks,ik,jk⟩ := ctx.high (ctx.sub _ a.2.1) (ctx.sub _ b.2.1)
  have kt := ctx.sub _ ks
  obtain ⟨_,x⟩ := a.1.get kt
  obtain ⟨_,y⟩ := b.1.get kt
  obtain ⟨_,_,c⟩ := ctx.cell kt
  have r := a.later ctx ks ik
  have t := b.later ctx ks jk
  rcases (ctx.row kt c).1.compare_eq_l Z.1 (ctx.point kt c (a.1.point x))
      (ctx.point kt c (b.1.point y)) with e|e|e
  · exact .inl (r.unique ctx t x (e.symm ▸ y))
  · exact .inr (.inl (r.ray ctx t x y e).below)
  exact .inr (.inr (t.ray ctx r y x e).below)

theoremₛ Rider_d.under (p₀ : Rider_d D θ S R i p) (ctx : Transport Z D θ S R)
    (hq : Path_d D θ q) (qp : Below_d D q p) :
    ∃ j, M.mem j S ∧ M.mem i j ∧ Rider_d D θ S R j q ∧
      ∃ y z, Ray_d D q p j y z := by
  obtain ⟨_,_,_,r⟩ := qp
  obtain ⟨j,js,ij,l⟩ := ctx.high (ctx.sub _ p₀.2.1) (hq.idx r.1)
  obtain ⟨_,y⟩ := hq.get (ctx.sub _ js)
  obtain ⟨_,z⟩ := p₀.1.get (ctx.sub _ js)
  have s := r.later ctx.toStage hq p₀.1 l y z
  exact ⟨j,js,ij,(p₀.later ctx js ij).lower ctx hq s,_,_,s⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
