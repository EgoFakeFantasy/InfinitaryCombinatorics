import MorassTwoTwinProduct

/-! # Transporting a joint comparison to a later tower

Copy the original upper witness and the two point graphs, retaining
their representatives and the maps on labels.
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

theoremₛ CarriesMark_d.copy (h : CarriesMark_d D m x y f g s)
    (low : Copies_d N D E) (xn : M.mem x N) (yn : M.mem y N) :
    CarriesMark_d E m x y f g s := by
  obtain ⟨_,pg,u⟩ := h
  exact ⟨_,pg.copy low xn yn,u⟩

theoremₛ TwinArc_d.copy (h₀ : TwinArc_d D U i j x y z w f g p q s t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D E) (up : Copies_d H U V) :
    TwinArc_d E V i j x y z w f g p q s t := by
  obtain ⟨_,_,_,_,_,_,ci,cj,l,m,h,lo,hi⟩ := h₀
  have ih := ctx.ord.transitive _ jh _ l.1
  have an := ctx.bound _ ih _ _ ci
  have bn := ctx.bound _ jh _ _ cj
  obtain ⟨xa,yb⟩ := m.1.fn.bound_l h.2.2.2.1
  obtain ⟨za,wb⟩ := m.1.fn.bound_l h.2.2.2.2.1
  exact ⟨_,_,_,_,_,_,(up _ ih _ _).mpr ci,(up _ jh _ _).mpr cj,up.leg jh l,m,h,
    lo.copy low (ctx.low.down an xa) (ctx.low.down bn yb),
    hi.copy low (ctx.low.down an za) (ctx.low.down bn wb)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
