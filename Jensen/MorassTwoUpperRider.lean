import MorassTwoGapRider

/-! # Local floors of the upper closure

At a fixed supporting row, the values of all paths
lying above the given family have a least element.
Taking the upper closure makes gaps visible.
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

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ floor_at (r : Rider_d D θ S R i p) (pa : M.mem p A) :
    ∃ q, LeastRider_d D θ S R A i q ∧ UnderPath_d D q p := by
  have it := ctx.sub _ r.2.1
  obtain ⟨u,_,c⟩ := ctx.cell it
  obtainₛ B, read := ⟪x ∈ u | ∃ q, Rider_d(D,θ,S,R,i,q) ∧ AboveRider_d(D,A,q) ∧
    rd_entry0_sat_l(i,x,q)⟫
  obtain ⟨z,iz⟩ := r.1.get it
  have above : AboveRider_d D A p := ⟨p,pa,.inl rfl⟩
  have zb := (read z).mpr ⟨ctx.point it c (r.1.point iz),p,r,above,iz⟩
  obtain ⟨x,xb,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨z,zb⟩
  obtain ⟨xu,q,h,v,ix⟩ := (read x).mp xb
  have least : ∀ t, Rider_d D θ S R i t → AboveRider_d D A t → UnderPath_d D q t := by
    intro t s a
    obtain ⟨y,iy⟩ := s.1.get it
    have yu := ctx.point it c (s.1.point iy)
    apply (h.up_to ctx s ix iy).mpr
    rcases (ctx.row it c).1.compare_eq_l Z.1 xu yu with e|l|l
    · exact .inl e
    · exact .inr l
    exact (min _ ((read _).mpr ⟨yu,t,s,a,iy⟩) l).elim
  exact ⟨q,⟨h,v,least⟩,least _ r above⟩

theoremₛ smaller (all : ∀ q, M.mem q A → Carried_d D θ S R q)
    (none : ¬ ∃ q, M.mem q A ∧ ∀ t, M.mem t A → UnderPath_d D q t)
    (p₀ : Carried_d D θ S R p) (a : AboveRider_d D A p) :
    ∃ q, M.mem q A ∧ Below_d D q p := by
  obtain ⟨r,ra,b⟩ := a
  by_cases bad : ∃ q, M.mem q A ∧ Below_d D q r
  · obtain ⟨q,qa,h⟩ := bad
    refine ⟨q,qa,?_⟩
    rcases b with rfl|l
    · exact h
    exact ctx.trans (all _ qa).path (all _ ra).path p₀.path h l
  apply False.elim
  apply none
  refine ⟨r,ra,?_⟩
  intro q qa
  rcases (all _ ra).compare ctx (all _ qa) with e|l|l
  · exact .inl e
  · exact .inr l
  exact (bad ⟨q,qa,l⟩).elim

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo
