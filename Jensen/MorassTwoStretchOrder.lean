import MorassTwoRestrictGaps

/-! # Realizing an ordered extension of a row

The source labels are the anchors of an abstract ordinal embedding.
On a wider row with enough space and the same gaps, a single actual
map factors through the abstract embedding and retains its gap set.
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

set_predicate Interpolates_d / morassTwoInterpolates_m (D i b α t m g) in M :=
  ⟪Map_d(D,i,b,m) ∧ SameGaps_d(m,t) ∧ Product_d(t,g,m) ∧
    ∃ w B, Cell_d(D,b,w,B) ∧ Arrow_d(α,w,g)⟫

theoremₛ order_fill (st : Stage Z D N) (bn : M.mem b N) (ij : M.mem i j)
    (ci : Cell_d D i u A) (cj : Cell_d D j v B) (leg : Map_d D j b f)
    (oa : M.IsOrdinal α) (data : Arrow_d u α t) (tail : TailSpace_d u α v r)
    (same : SameGaps_d f t) : ∃ m g, Interpolates_d D i b α t m g := by
  have jn := st.down bn leg.1
  have uv := st.point jn cj (width_point st jn ij ci)
  obtain ⟨w,C,cb⟩ := st.cell bn
  have ctx : Stretch Z D N j b u α v w t f r :=
    ⟨st,bn,⟨_,cj⟩,⟨_,cb⟩,leg,(st.row (st.down jn ij) ci).1,oa,
      (st.row jn cj).1.transitive _ uv,data,tail,fun _ g => (same _).mpr g⟩
  obtain ⟨_,_,l,h,e,p⟩ := ctx.restrict ij ci same
  exact ⟨_,_,l,h,p,w,C,cb,e⟩

theoremₛ Interpolates_d.copy (it : Interpolates_d D i b α t m g)
    (keep : Copies_d N D E) (bn : M.mem b N) : Interpolates_d E i b α t m g := by
  obtain ⟨leg,gaps,prod,w,B,cell,arr⟩ := it
  exact ⟨keep.leg bn leg,gaps,prod,w,B,(keep _ bn _ _).mpr cell,arr⟩

theoremₛ Interpolates_d.exact_cuts (it : Interpolates_d D i b α t m g)
    (gaps : ExactCuts_d X t) : ExactCuts_d X m :=
  fun x => (it.2.1 x).trans (gaps x)

end InfinitaryCombinatorics.Jensen.MorassTwo
