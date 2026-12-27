import MorassTwoBranchLimit

/-! # Exact first differences at marked inputs

The first difference in the image has an antecedent, and this
antecedent is already the first difference below. Uniqueness now gives
the forward implication at the specified point.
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

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ first_iff (tracks : TracksDifference_d D a m) (ja : M.mem j a)
    (p : SquareLeg_d D a m i j u v f g) (q : SquareLeg_d D a m i j u v e r)
    (lab : Label_d D i x) (pt : Point_d m i x t) :
    FirstDifference_d f e x ↔ FirstDifference_d g r t := by
  refine ⟨?_,fun first => ctx.before p q first lab pt⟩
  intro first
  have jn := ctx.source p.1
  have vn := ctx.target p.1 p.2.2.2.1
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.low.down jn p.2.1.1)
  obtain ⟨_,_,cj⟩ := ctx.low.cell jn
  have un := ctx.low.down vn (ctx.image p).1
  obtain ⟨_,_,cu⟩ := ctx.low.cell un
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  obtain ⟨_,_,least⟩ := ((ctx.differ_iff p q lab pt).mpr first.1).first Z
    (ctx.low.arrow vn cu cv (ctx.image p)) (ctx.low.row un cu).1
  obtain ⟨_,l,h⟩ := tracks _ ja _ _ _ _ _ _ _ _ p q least
  obtain rfl := first.unique Z (ctx.low.arrow jn ci cj p.2.1)
    (ctx.low.row (ctx.low.down jn p.2.1.1) ci).1 (ctx.before p q least l h)
  exact ctx.em.point_eq (.inr (ctx.old p)) lab h pt ▸ least

theoremₛ first_preimage (tracks : TracksDifference_d D a m) (ja : M.mem j a)
    (p : SquareLeg_d D a m i j u v f g) (q : SquareLeg_d D a m i j u v e r) :
    FirstDifference_d g r t ↔ ∃ x, Label_d D i x ∧ Point_d m i x t ∧
      FirstDifference_d f e x := by
  constructor
  · intro first
    obtain ⟨_,lab,pt⟩ := tracks _ ja _ _ _ _ _ _ _ _ p q first
    exact ⟨_,lab,pt,ctx.before p q first lab pt⟩
  rintro ⟨_,lab,pt,first⟩
  exact (ctx.first_iff tracks ja p q lab pt).mp first

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
