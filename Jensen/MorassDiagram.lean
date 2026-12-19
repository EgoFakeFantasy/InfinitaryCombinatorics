import SquareInheritance

/-! # A simplified gap-one morass in the language of sets

A row of D at j is the pair (width, incoming arrows). An incoming
arrow is a pair (source index, graph). In particular functions carry
no values off their domain. The stage bound h is exclusive so the same
clauses apply during recursion and after adjoining the last row.

The numbering follows the usual P0–P5 convention. At a limit, two
arrows with the same source must admit a common final factor. The
mixed-source version follows by first factoring the earlier arrow.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Cell_d / cell_m (D j w A) in M :=
  ⟪∃ z, rd_entry0_sat_l(j,z,D) ∧ kpair_sat_l(z,w,A)⟫

set_predicate Table_d / table_m (D h) in M :=
  ⟪(∀ j ∈ h, ∃ w A, Cell_d(D,j,w,A)) ∧
    ∀ j ∈ h, ∀ w A v B, Cell_d(D,j,w,A) → Cell_d(D,j,v,B) →
      Same_d(w,v) ∧ Same_d(A,B)⟫

set_predicate Arrow_d / arrow_m (u w f) in M :=
  ⟪fn0_sat_l(u,w,f) ∧ ∀ x y a b, rd_entry0_sat_l(x,a,f) → rd_entry0_sat_l(y,b,f) →
    (x ∈ y ↔ a ∈ b)⟫

set_predicate Product_d / product_m (f g h) in M :=
  ⟪∀ x y z, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(y,z,g) → rd_entry0_sat_l(x,z,h)⟫

set_predicate Triangle_d / triangle_m (i j B A) in M :=
  ⟪(∀ f g, rd_entry0_sat_l(i,f,B) → rd_entry0_sat_l(j,g,A) →
      ∃ h, rd_entry0_sat_l(i,h,A) ∧ Product_d(f,g,h)) ∧
    ∀ h, rd_entry0_sat_l(i,h,A) → ∃ f g,
      rd_entry0_sat_l(i,f,B) ∧ rd_entry0_sat_l(j,g,A) ∧ Product_d(f,g,h)⟫

set_predicate Fixed_d / fixedRow_m (w f) in M :=
  ⟪∀ x ∈ w, rd_entry0_sat_l(x,x,f)⟫

set_predicate Fork_d / fork_m (i u A) in M :=
  ⟪∃ f s, rd_entry0_sat_l(i,f,A) ∧ Fixed_d(u,f) ∧ rd_entry0_sat_l(i,s,A) ∧
    (∃ d ∈ u, Fixed_d(d,s) ∧ ∃ y, rd_entry0_sat_l(d,y,s) ∧ ¬ y ∈ u) ∧
    ∀ g, rd_entry0_sat_l(i,g,A) → Same_d(g,f) ∨ Same_d(g,s)⟫

set_predicate Join_d / joinRow_m (D i j A f g) in M :=
  ⟪∃ k ∈ j, i ∈ k ∧ ∃ v B h p q, Cell_d(D,k,v,B) ∧ rd_entry0_sat_l(k,h,A) ∧
    rd_entry0_sat_l(i,p,B) ∧ rd_entry0_sat_l(i,q,B) ∧ Product_d(p,h,f) ∧ Product_d(q,h,g)⟫

set_predicate Row_d / morassRow_m (D j w A) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(w) ∧ (∃ x, x ∈ w) ∧
    (Formula.satisfies_isEmpty_iff(j) → ∃ e, Formula.satisfies_isEmpty_iff(e) ∧
      Formula.satisfies_isSuccessor_iff(w,e)) ∧
    (∀ i ∈ j, ∀ u B, Cell_d(D,i,u,B) → ∀ f, rd_entry0_sat_l(i,f,A) → Arrow_d(u,w,f)) ∧
    (∀ k ∈ j, ∀ v B, Cell_d(D,k,v,B) → ∀ i ∈ k, Triangle_d(i,k,B,A)) ∧
    (∀ i ∈ j, ∀ u B, Cell_d(D,i,u,B) → Formula.satisfies_isSuccessor_iff(j,i) → Fork_d(i,u,A)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(j) → ∀ i ∈ j, ∀ f g,
      rd_entry0_sat_l(i,f,A) → rd_entry0_sat_l(i,g,A) → Join_d(D,i,j,A,f,g)) ∧
    ∀ i ∈ j, ∀ y ∈ w, ∃ k ∈ j, ∃ f x, rd_entry0_sat_l(k,f,A) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate Diagram_d / diagram_m (D h) in M :=
  ⟪Table_d(D,h) ∧ ∀ j ∈ h, ∀ w A, Cell_d(D,j,w,A) → Row_d(D,j,w,A)⟫

end InfinitaryCombinatorics.Jensen.Morass
