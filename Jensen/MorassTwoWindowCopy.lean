import MorassTwoTwinWindow
import MorassTwoArcCopy

/-! # Persistence of selected split windows

Both actual split locations, including the intermediate stage,
survive when a later tower copies the original tables.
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

theoremₛ TwinWindow_d.copy (h : TwinWindow_d D U i k x y z w f g)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (low : Copies_d N D E) (up : Copies_d H U V) :
    TwinWindow_d E V i k x y z w f g := by
  obtain ⟨xz,_,_,_,_,_,_,yr,p,l,q,b,c,v⟩ := h
  have jh := ctx.ord.transitive _ kh _ q.1.1
  exact ⟨xz,_,_,_,_,_,_,yr,p.copy ctx jh low up,l,q.copy ctx kh low up,
    b.copy ctx jh low up,c.copy ctx kh low up,v⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
