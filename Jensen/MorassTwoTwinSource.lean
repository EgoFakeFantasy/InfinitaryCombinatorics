import MorassTwoTwinLeg

/-! # Transporting the second source marking

At the later source coordinate the first leg acts on all labels. Push
its marking along this action before installing the second comparison.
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

theoremₛ PointGraph_d.push (pg : PointGraph_d D z r m e) (st : Stage Z D N)
    (zn : M.mem z N) (rn : M.mem r N) (mark : RowMark_d D z σ f) :
    ∃ p, RowMark_d D r σ p ∧ Product_d f e p := by
  obtain ⟨_,_,c,a⟩ := mark
  obtain ⟨_,_,d⟩ := st.cell rn
  obtain ⟨_,b,h⟩ := arrow_product Z a (pg.arrow st zn rn c d)
  exact ⟨_,⟨_,_,d,b⟩,h⟩

theoremₛ SingleWitness_d.later (p₀ : SingleWitness_d D U i j x y m d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (xz : M.mem x z) (site : Pt_d U i z) (mark : RowMark_d D z σ f) :
    ∃ r e p, M.mem y r ∧ Pt_d U j r ∧ PointGraph_d D z r m e ∧
      RowMark_d D r σ p ∧ Product_d f e p := by
  obtain ⟨a,A,ci,za⟩ := site
  obtain ⟨b,B,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨_,a₀,u⟩ := p₀.at_rows ctx jh ci cj
  obtain ⟨r,zr⟩ := a₀.1.get za
  have rb := (a₀.1.fn.bound_l zr).2
  have yr := (a₀.1.strict u.2.1 zr).mp xz
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ jh _ p₀.1.1) _ _ ci) za
  have rn := ctx.low.down (ctx.bound _ jh _ _ cj) rb
  obtain ⟨e,g⟩ := ((ctx.stages.row jh cj).map ci p₀.1).point_graph ctx.low zn rn
    (.inr za) (a₀.level zr)
  obtain ⟨p,mk,h⟩ := g.push ctx.low zn rn mark
  exact ⟨r,e,p,yr,⟨_,_,cj,rb⟩,g,mk,h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
