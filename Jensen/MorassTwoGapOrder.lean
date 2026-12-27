import MorassTwoGapMinimum

/-! # The exact obstruction to adding the requested row

A completed transport enumerates all carried paths, so the
gap paths inherit a well-order. Conversely the gap criterion
supplies precisely the order input to the existing construction.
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

theoremₛ TransportEnd_d.minimum (e : TransportEnd_d κ D θ S R J F U) (ctx : Transport Z D θ S R) :
    CarrierMin_d D θ S R := by
  obtain ⟨_,_,P,T,w,_,c,num,_⟩ := e
  rintro A all ⟨p,pa⟩
  obtainₛ X, read := ⟪x ∈ w | ∃ q ∈ A, rd_entry0_sat_l(q,x,T)⟫
  have mem {p} (h : M.mem p A) := (c _).mpr (all _ h)
  obtain ⟨_,h,e⟩ := num.1.2.1 p (mem pa)
  obtain ⟨x,m,low⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨h,p,pa,e⟩⟩
  obtain ⟨_,q,qa,qx⟩ := (read _).mp m
  refine ⟨q,qa,?_⟩
  intro r ra
  obtain ⟨y,yw,ry⟩ := num.1.2.1 r (mem ra)
  rcases (all _ qa).compare ctx (all _ ra) with b|b|b
  · exact .inl b
  · exact .inr b
  exact (low y ((read y).mpr ⟨yw,r,ra,ry⟩) ((num.2.2.2 _ _ _ _ ry qx).mp b)).elim

theoremₛ Transport.completion_iff (ctx : Transport Z D θ S R) (base : Base Z ω κ)
    (tk : M.mem θ κ) (width : NarrowLevels_d D θ κ)
    (bounds : RowBounds_d D S R) (jt : M.SuccessorOf J θ) :
    (∃ F U, TransportEnd_d κ D θ S R J F U) ↔ GapRiderMin_d D θ S R :=
  ⟨fun ⟨_,_,e⟩ => (e.minimum ctx).gaps,
    fun h => ctx.realize_of_minimum base tk width (ctx.gap_minimum h) bounds jt⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
