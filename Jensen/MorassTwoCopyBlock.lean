import MorassTwoInsertOrder

/-! # A later small row with space above the original labels

Use the same internal ordinal reindexing as in the construction of a
fork. Its restriction to α fits above u in some ordinal below κ.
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

theoremₛ tail_space (base : Base Z ω κ) (uk : M.mem u κ) (ne : ∃ x, M.mem x u)
    (ak : M.mem α κ) : ∃ δ r, M.mem δ κ ∧ TailSpace_d u α δ r := by
  let I := pairs Z
  obtain ⟨e,eu,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
  obtain ⟨_,_,next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨g,_,_,shift,_⟩ := ot_gap_reindex_l I Z base.reg eu uk next
  have fn := shift.map_l I
  obtain ⟨δ,dk,ad⟩ := fn.2.2 _ ak
  obtainₛ r, sf, read := ⟪x ∈ α ↦ y ∈ δ | rd_entry0_sat_l(x,y,g)⟫ using I
  case total =>
    intro x xa
    obtain ⟨_,_,h⟩ := fn.2.2 _ (base.ord.transitive _ ak _ xa)
    exact ⟨_,h⟩
  case unique => exact fun _ _ _ _ p q => fn.1.2 _ _ _ p q
  case bound => exact fun _ _ xa h => (shift.order_l I h ad).mp xa
  refine ⟨δ,r,dk,⟨fn0_of_function_l (ZF.modelsKP Z) sf,?_⟩,?_⟩
  · intro x y a b p q
    exact shift.order_l I ((read _ _).mp p).2 ((read _ _).mp q).2
  intro x y p
  obtain ⟨xa,h⟩ := (read _ _).mp p
  rcases base.ord.compare_eq_l Z.1 (base.ord.transitive _ uk _ eu)
      (base.ord.transitive _ ak _ xa) with rfl|l|l
  · exact .inl (fn.1.2 _ _ _ (shift.move_l I) h)
  · exact .inr ((shift.order_l I (shift.move_l I) h).mp l)
  exact (min _ ((base.ord.mem uk).transitive _ eu _ l) l).elim

theoremₛ row_dominates_index (st : Stage Z D N) (jn : M.mem j N)
    (c : Cell_d D j v A) : Le_d j v := by
  obtainₛ X, read := ⟪k ∈ N | ∃ b B, Cell_d(D,k,b,B) ∧ b ∈ k⟫
  apply Classical.byContradiction
  intro bad
  have vj := Le_d.lt_of_not_rev Z (st.row jn c).1 (st.ord.mem jn) bad
  obtain ⟨_,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨jn,_,_,c,vj⟩⟩
  obtain ⟨kn,b,B,d,bk⟩ := (read _).mp m
  obtain ⟨_,_,cb⟩ := st.cell (st.down kn bk)
  exact min _ ((read _).mpr ⟨st.down kn bk,_,_,cb,st.point kn d (width_point st kn bk cb)⟩) bk

end InfinitaryCombinatorics.Jensen.MorassTwo
