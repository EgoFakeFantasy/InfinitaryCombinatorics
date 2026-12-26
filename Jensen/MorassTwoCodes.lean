import MorassCriterion

/-! # Codes for a three-component embedding

A code is a triple of relations. Its keys are an ordinal, a pair
(level, label), and a triple (source, target, lower arrow). Values
off the indicated truncation are ignored. Arrow graphs are members
of the same lower table used by the gap-one statement.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Le_d / morassTwoLe_m (i j) in M :=
  ⟪Same_d(i,j) ∨ i ∈ j⟫

set_predicate Label_d / morassTwoLabel_m (D i x) in M :=
  ⟪∃ w A, Cell_d(D,i,w,A) ∧ x ∈ w⟫

set_predicate Leg_d / morassTwoLeg_m (D i j e) in M :=
  ⟪i ∈ j ∧ ∃ w A, Cell_d(D,j,w,A) ∧ rd_entry0_sat_l(i,e,A)⟫

set_predicate Critical_d / morassTwoCritical_m (D i x) in M :=
  ⟪∃ j w A e y, Formula.satisfies_isSuccessor_iff(j,i) ∧ Cell_d(D,i,w,A) ∧
    x ∈ w ∧ Leg_d(D,i,j,e) ∧ Fixed_d(x,e) ∧ rd_entry0_sat_l(x,y,e) ∧ ¬ y ∈ w⟫

set_predicate Parts_d / morassTwoParts_m (m L P T) in M :=
  ⟪∃ z, kpair_sat_l(m,L,z) ∧ kpair_sat_l(z,P,T)⟫

set_predicate Level_d / morassTwoLevel_m (m i j) in M :=
  ⟪∃ L P T, Parts_d(m,L,P,T) ∧ rd_entry0_sat_l(i,j,L)⟫

set_predicate Point_d / morassTwoPoint_m (m i x y) in M :=
  ⟪∃ L P T z, Parts_d(m,L,P,T) ∧ kpair_sat_l(z,i,x) ∧ rd_entry0_sat_l(z,y,P)⟫

set_predicate Image_d / morassTwoImage_m (m i j e t) in M :=
  ⟪∃ L P T z w, Parts_d(m,L,P,T) ∧ kpair_sat_l(z,j,e) ∧
    kpair_sat_l(w,i,z) ∧ rd_entry0_sat_l(w,t,T)⟫

/-- The three function conditions are imposed exactly on the source,
including its last level. -/
set_predicate Functions_d / morassTwoFunctions_m (D a b m) in M :=
  ⟪(∀ i, Le_d(i,a) → ∃ j, Le_d(j,b) ∧ Level_d(m,i,j) ∧
      ∀ k, Level_d(m,i,k) → Same_d(k,j)) ∧
    (∀ i j x, Le_d(i,a) → Level_d(m,i,j) → Label_d(D,i,x) →
      ∃ y, Label_d(D,j,y) ∧ Point_d(m,i,x,y) ∧ ∀ z, Point_d(m,i,x,z) → Same_d(z,y)) ∧
    ∀ i j u v e, Le_d(j,a) → Level_d(m,i,u) → Level_d(m,j,v) → Leg_d(D,i,j,e) →
      ∃ t, Leg_d(D,u,v,t) ∧ Image_d(m,i,j,e,t) ∧ ∀ r, Image_d(m,i,j,e,r) → Same_d(r,t)⟫

theoremₛ Functions_d.level (h : Functions_d D a b m) (l : Le_d i a) :
    ∃ j, Le_d j b ∧ Level_d m i j ∧ ∀ k, Level_d m i k → k = j :=
  h.1 _ l

theoremₛ Functions_d.point (h : Functions_d D a b m) (l : Le_d i a) (t : Level_d m i j)
    (r : Label_d D i x) : ∃ y, Label_d D j y ∧ Point_d m i x y ∧ ∀ z, Point_d m i x z → z = y :=
  h.2.1 _ _ _ l t r

theoremₛ Functions_d.image (h : Functions_d D a b m) (l : Le_d j a) (u' : Level_d m i u)
    (v' : Level_d m j v) (r : Leg_d D i j e) :
    ∃ t, Leg_d D u v t ∧ Image_d m i j e t ∧ ∀ z, Image_d m i j e z → z = t :=
  h.2.2 _ _ _ _ _ l u' v' r

end InfinitaryCombinatorics.Jensen.MorassTwo
