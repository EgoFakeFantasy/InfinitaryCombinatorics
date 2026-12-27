import MorassTwoRoomPivot

/-! # One entrance and one table on the same tower

The two upper embeddings in the conclusion have distinct
roles. The last right branch installs the entrance. A pivot
starting on the original tower carries it and every arrow
coming into the chosen row.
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

set_predicate RowRoom_d / morassTwoRowRoom_m (F i b u w α X m) in M :=
  ⟪Map_d(F,i,b,m) ∧ (∃ B, Cell_d(F,b,w,B)) ∧ ExactCuts_d(X,m) ∧ Roomy_d(u,w,α,m)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CommonBranch_d / morassTwoCommonBranch_m
    (κ D U h a i u α X F K W R k l b c w m n) in M using I :=
  ⟪h ∈ k ∧ Formula.satisfies_isSuccessor_iff(l,k) ∧ Tower_d(κ,F,K,W,R,l,c) ∧
    Keeps_d(D,U,h,F,W) ∧ (∃ B, Cell_d(W,k,b,B)) ∧ RowRoom_d(F,i,b,u,w,α,X,m) ∧
    Leg_d(W,k,l,n) ∧ Right_d(F,b,c,i,n) ∧ First_d(F,i,m,n) ∧
    RoomPivot_d(F,W,h,a,i,k,b,l,m) ∧ AllMarks_d(u,w,α,m)⟫

theoremₛ RowRoom_d.copy (h : RowRoom_d D i b u w α X m) (p : Copies_d N D E)
    (bn : M.mem b N) : RowRoom_d E i b u w α X m := by
  obtain ⟨l,⟨_,cb⟩,d,r⟩ := h
  exact ⟨p.leg bn l,⟨_,(p _ bn _ _).mpr cb⟩,d,r⟩

theoremₛ RowRoom_d.marks (h : RowRoom_d D i b u w α X m)
    (st : Stage Z D N) (bn : M.mem b N) (ci : Cell_d D i u A) : AllMarks_d u w α m := by
  obtain ⟨l,⟨_,cb⟩,_,r⟩ := h
  exact r.all_marks Z (st.row (st.down bn l.1) ci).1 (st.row bn cb).1

end InfinitaryCombinatorics.Jensen.MorassTwo
