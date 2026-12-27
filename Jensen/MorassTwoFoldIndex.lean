import MorassTwoFoldMinimum

/-! # Using the same ordinal to rank columns and paths

Pull back the horizontal enumeration along the matching. Uniqueness
of ordinal listings identifies it with any already chosen column rank.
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

set_predicate FoldIndex_d / morassTwoFoldIndex_m (D U p N J S R B T) in M :=
  ⟪∀ r y, rd_entry0_sat_l(r,y,T) ↔
     ∃ q, LinkedColumn_d(D,U,p,N,J,S,R,r,q) ∧ rd_entry0_sat_l(q,y,B)⟫

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ index (paths : Carriers_d D N S R P) (ow : M.IsOrdinal w)
    (num : Enumeration_d D P B w) :
    ∃ T, ColumnRank_d D U p T w ∧ FoldIndex_d D U p N J S R B T := by
  let I := pairs Z
  obtain ⟨X,cols⟩ := chain.col.column_set
  obtainₛ Y, add := ⟪X ∪ w⟫
  obtainₛ T, rel, graph := ⟪r, y ∈ Y | ∃ q, LinkedColumn_d(D,U,p,N,J,S,R,r,q) ∧
    rd_entry0_sat_l(q,y,B)⟫ using I
  have read : FoldIndex_d D U p N J S R B T := by
    intro r y
    refine (graph r y).trans ⟨fun h => h.2.2,fun a => ⟨?_,?_,a⟩⟩
    · obtain ⟨_,d,_⟩ := a
      exact (add _).mpr (.inl ((cols r).mpr d.1))
    obtain ⟨_,_,e⟩ := a
    exact (add _).mpr (.inr (num.1.bound_l e).2)
  refine ⟨T,⟨ow,rel.1,?_,?_,?_,?_⟩,read⟩
  · intro r y h
    obtain ⟨_,d,e⟩ := (read _ _).mp h
    exact ⟨d.1,(num.1.bound_l e).2⟩
  · intro r a
    obtain ⟨q,d⟩ := chain.from_column a
    obtain ⟨_,_,t⟩ := num.1.2.1 _ ((paths _).mpr d.carried)
    exact ⟨_,(read _ _).mpr ⟨q,d,t⟩⟩
  · intro y yw
    obtain ⟨q,m,e⟩ := num.2.1 _ yw
    obtain ⟨_,d⟩ := chain.from_path ((paths _).mp m)
    exact ⟨_,(read _ _).mpr ⟨q,d,e⟩⟩
  intro r s x y rx sy
  obtain ⟨_,d,f⟩ := (read _ _).mp rx
  obtain ⟨_,e,g⟩ := (read _ _).mp sy
  exact (chain.comparison d e).trans (num.2.2.2 _ _ _ _ f g)

theoremₛ index_eq (paths : Carriers_d D N S R P) (ow : M.IsOrdinal w)
    (num : Enumeration_d D P B w) (col : ColumnRank_d D U p T v) :
    v = w ∧ FoldIndex_d D U p N J S R B T := by
  obtain ⟨_,a,b⟩ := chain.index paths ow num
  obtain ⟨rfl,e⟩ := col.unique Z a
  exact ⟨e,b⟩

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
