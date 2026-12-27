import MorassTwoBranchAction

/-! # First differences in a tower with a last row

The direct gap proof uses a limit lower height. Extend a closed tower
to proper tables in the same width bound, transfer the old witnesses
and read the conclusion on the original graphs.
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

theoremₛ Rail_d.copy (rail : Rail_d U i x z j y w m)
    (oh : M.IsOrdinal H) (jh : M.mem j H) (up : Copies_d H U V) :
    Rail_d V i x z j y w m := by
  obtain ⟨p,h,⟨_,_,ci,za⟩,a,b⟩ := rail
  exact ⟨up.leg jh p,h,⟨_,_,(up _ (oh.transitive _ jh _ p.1) _ _).mpr ci,za⟩,a,b⟩

theoremₛ Rung_d.copy (p : Rung_d D U i x z e j y w r)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D F) (up : Copies_d H U V) :
    Rung_d F V i x z e j y w r := by
  obtain ⟨l,h,m,rail,img⟩ := p
  obtain ⟨_,_,ci,za⟩ := rail.2.2.1
  obtain ⟨_,_,cj,wb⟩ := rail.target ctx jh
  have ih := ctx.ord.transitive _ jh _ rail.1.1
  exact ⟨low.leg (ctx.low.down (ctx.bound _ ih _ _ ci) za) l,
    low.leg (ctx.low.down (ctx.bound _ jh _ _ cj) wb) h,m,rail.copy ctx.ord jh up,img⟩

theoremₛ BranchAction_d.restrict (h : BranchAction_d F V j)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (low : Copies_d N D F) (up : Copies_d H U V) : BranchAction_d D U j := by
  intro _ _ _ _ _ _ _ _ rail p
  obtain ⟨a,b⟩ := h _ _ _ _ _ _ _ _ (rail.copy ctx.ord jh up) (p.copy ctx jh low up)
  exact ⟨fun _ _ _ q => a _ _ _ (q.copy ctx jh low up),b⟩

theoremₛ TowerAt_d.branch_action (tower : TowerAt_d (pairs Z) κ D U j)
    (base : Base Z ω κ) : BranchAction_d D U j := by
  obtain ⟨_,_,tab,keep,_⟩ := tower.extend base κ
  have up : UpperDiagram Z _ κ _ κ :=
    ⟨⟨base.ord,tab.1⟩,base.ord,tab.2.2.1,tab.2.2.2.2.1.1⟩
  have h := up.branch_action base.lim (tower.small base.ord)
  obtain ⟨_,_,_,top,_⟩ := tower
  have c := keep.copies top
  exact h.restrict (top.upper base.ord) top.2.2.2.2.2.1.predecessor_mem c.1 c.2

end InfinitaryCombinatorics.Jensen.MorassTwo
