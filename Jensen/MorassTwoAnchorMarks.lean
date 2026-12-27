import MorassTwoAnchorChoice

/-! # Propagation of marked composites

When the marks at the source are related by a horizontal map,
the same equation at the target holds on the range of the prescribed
comparison. This statement only needs a single input.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ MarkedSquare_d.product_at
    (sq : MarkedSquare_d D U i j x y z w f g p q s s)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (carry : Rung_d D U i x z e j y w r)
    (old : RowMark_d D x σ f) (new : RowMark_d D y β g) (as' : Arrow_d σ β s)
    (fe : Product_d f e p) (uv : Rd_entry_d u v s)
    (vl : Rd_entry_d v l g) (lt : Rd_entry_d l t r) : Rd_entry_d v t q := by
  obtain ⟨_,_,_,_,_,_,_,_,ci,cj,rail,_,_,d,_,pn,lower,higher,all⟩ := sq
  obtain ⟨_,step,_,pull⟩ := all _ carry.1
  obtain rfl := step.unique ctx jh carry
  obtain ⟨za,wb,_⟩ := rail.bounds ctx jh ci cj
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ jh _ rail.1.1) _ _ ci) za
  have wn := ctx.low.down (ctx.bound _ jh _ _ cj) wb
  obtain ⟨_,_,cx,af⟩ := old
  obtain ⟨_,_,_,ag⟩ := new
  obtain ⟨_,_,_,_,_,_,cz,_,an'⟩ := id pn
  obtain ⟨_,ua⟩ := af.get (as'.fn.bound_l uv).1
  have lab : Label_d D x _ := ⟨_,_,cx,(af.fn.bound_l ua).2⟩
  obtain ⟨_,ab⟩ := ctx.low.get zn carry.1 lab
  obtain ⟨_,al⟩ := ctx.low.get (ctx.low.down wn carry.2.1.1) d lab
  obtain rfl := ag.eq (lower.1 _ _ _ _ ua uv al) vl
  obtain ⟨_,bt⟩ := an'.get (ctx.low.point zn cz (ctx.low.bounds zn carry.1 ab).2)
  obtain rfl := ctx.low.value wn carry.2.1 (pull.1 _ _ _ _ ab al bt) lt
  exact higher.1 _ _ _ _ (fe _ _ _ ua ab) uv bt

theoremₛ RowMark_d.along (mark : RowMark_d D x σ f)
    (st : Stage Z D N) (zn : M.mem z N) (leg : Leg_d D x z e) :
    ∃ p, RowMark_d D z σ p ∧ Product_d f e p := by
  obtain ⟨_,_,cx,af⟩ := mark
  obtain ⟨_,_,cz⟩ := st.cell zn
  obtain ⟨_,ap,mul⟩ := arrow_product Z af (st.arrow zn cx cz leg)
  exact ⟨_,⟨_,_,cz,ap⟩,mul⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
