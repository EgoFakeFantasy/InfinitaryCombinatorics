import MorassTwoArcProduct

/-! # Composition with the same upper witness for both coordinates

Take the product supplied by the upper tower once. Its level
map has exactly the two prescribed gaps, and each square is
transported to this specific product.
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

variable {s' t' : M.Domain}

theoremₛ TwinArc_d.compose (p₀ : TwinArc_d D U i j x y z w f g p q s t)
    (q₀ : TwinArc_d D U j k y u w v g h q r s' t')
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (asi : Arrow_d α β s) (asj : Arrow_d β γ s') (ask : Arrow_d α γ S)
    (ati : Arrow_d δ η t) (atj : Arrow_d η ξ t') (atk : Arrow_d δ ξ T)
    (ps : Product_d s s' S) (pt : Product_d t t' T) :
    TwinArc_d D U i k x u z v f h p r S T := by
  obtain ⟨a,A,b,B,m,_,ci,cj,l,one,first,lo,hi⟩ := p₀
  obtain ⟨_,_,c,C,n,_,cj',ck,e,two,next,lo',hi'⟩ := q₀
  have jh := ctx.ord.transitive _ kh _ e.1
  have ih := ctx.ord.transitive _ jh _ l.1
  obtain ⟨rfl,_⟩ := ctx.stages.1.eq jh cj cj'
  have row := ctx.stages.row kh ck
  obtain ⟨d,leg,mul⟩ := (row.triple l.1 e.1 ci).1 _ _ l e
  have em := row.map ci leg
  have oa := ctx.stages.ord ih ci
  have oc := ctx.stages.ord kh ck
  obtain ⟨_,map⟩ := em.level_map Z oa oc
  have gap := first.compose next Z oa (ctx.stages.ord jh cj) oc one.1 two.1 map.1
    (one.product two map em mul)
  have an := ctx.bound _ ih _ _ ci
  have bn := ctx.bound _ jh _ _ cj
  have cn := ctx.bound _ kh _ _ ck
  obtain ⟨xa,yb⟩ := one.1.fn.bound_l first.2.2.2.1
  obtain ⟨za,wb⟩ := one.1.fn.bound_l first.2.2.2.2.1
  have un := ctx.low.down cn (two.1.fn.bound_l next.2.2.2.1).2
  have vn := ctx.low.down cn (two.1.fn.bound_l next.2.2.2.2.1).2
  exact ⟨_,_,_,_,d,_,ci,ck,leg,map,gap,
    lo.compose lo' ctx.low (ctx.low.down an xa) (ctx.low.down bn yb) un mul xa asi asj ask ps,
    hi.compose hi' ctx.low (ctx.low.down an za) (ctx.low.down bn wb) vn mul za ati atj atk pt⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
