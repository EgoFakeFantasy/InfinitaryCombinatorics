import MorassTwoGuideLimit

/-! # Gaps seen through a shorter source row

When a source map skips the input of a jump, its first value beyond that
input still witnesses a jump of the composite. The top of the new jump
can be larger than the original one.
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

theoremₛ ArrowGap_d.crossing (gap : ArrowGap_d g c) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Arrow_d b d g) (ah : Arrow_d a d h)
    (ob : M.IsOrdinal b) (od : M.IsOrdinal d) (mul : Product_d f g h)
    (ce : Rd_entry_d c e g) (ux : Rd_entry_d u x f) (xz : Rd_entry_d x z g) (cx : Le_d c x) :
    ∃ r y, Rd_entry_d r y h ∧ ArrowGap_d h r ∧ Le_d e y ∧ Le_d y z := by
  obtain ⟨_,p,t,te,prior⟩ := gap
  obtain rfl := ag.eq ce p
  obtainₛ A, above := ⟪r ∈ a | ∃ v, rd_entry0_sat_l(r,v,f) ∧ Le_d(c,v)⟫
  obtain ⟨r,m,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨u,(above _).mpr ⟨(af.fn.bound_l ux).1,x,ux,cx⟩⟩
  obtain ⟨_,v,rv,cv⟩ := (above _).mp m
  obtain ⟨y,vy⟩ := ag.get (af.fn.bound_l rv).2
  have ey : Le_d e y := by
    rcases cv with rfl|l
    · exact .inl (ag.eq ce vy)
    exact .inr ((ag.strict ce vy).mp l)
  have yz : Le_d y z := by
    rcases ob.compare_eq_l Z.1 (af.fn.bound_l rv).2 (af.fn.bound_l ux).2 with rfl|l|l
    · exact .inl (ag.eq vy xz)
    · exact .inr ((ag.strict vy xz).mp l)
    exact (least u ((above _).mpr ⟨(af.fn.bound_l ux).1,x,ux,cx⟩) ((af.strict ux rv).mpr l)).elim
  have ry := mul _ _ _ rv vy
  have ty := ey.below (od.mem (ag.fn.bound_l vy).2) te
  refine ⟨r,y,ry,⟨y,ry,t,ty,?_⟩,ey,yz⟩
  intro i ir j ij
  obtain ⟨k,ik⟩ := af.get (ah.fn.bound_l ij).1
  obtain ⟨_,kj⟩ := ag.get (af.fn.bound_l ik).2
  obtain rfl := ah.eq (mul _ _ _ ik kj) ij
  refine prior _ ?_ _ kj
  apply Le_d.lt_of_not_rev Z (ob.mem (af.fn.bound_l ik).2) (ob.mem (ag.fn.bound_l ce).1)
  exact fun ck => least i ((above i).mpr ⟨(af.fn.bound_l ik).1,k,ik,ck⟩) ir

end InfinitaryCombinatorics.Jensen.MorassTwo
