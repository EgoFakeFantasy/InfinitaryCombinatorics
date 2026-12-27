import MorassTwoSinglePass

/-! # The lower table read from a moving level

Keep every pivot arrow between the selected coordinates. Each upper
extension may have many representatives. No global choice of upper
maps or of their lower components is made.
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

set_predicate ShiftArrow_d / morassTwoShiftArrow_m (D U P x y d) in M :=
  ⟪∃ i j a A m, rd_entry0_sat_l(i,x,P) ∧ rd_entry0_sat_l(j,y,P) ∧
    Cell_d(U,i,a,A) ∧ Leg_d(U,i,j,m) ∧ Pivot_d(D,a,m,x,y,d)⟫

set_predicate ShiftTable_d / morassTwoShiftTable_m (D N U P S R) in M :=
  ⟪(∀ x, x ∈ S ↔ ∃ i, rd_entry0_sat_l(i,x,P)) ∧
    ∀ y ∈ N, ∀ x d, Map_d(R,x,y,d) ↔ ShiftArrow_d(D,U,P,x,y,d)⟫

set_predicate ShiftRow_d / morassTwoShiftRow_m (D U P y A) in M :=
  ⟪∀ t, t ∈ A ↔ ∃ x d, kpair_sat_l(t,x,d) ∧ ShiftArrow_d(D,U,P,x,y,d)⟫

theoremₛ ShiftArrow_d.leg (m : ShiftArrow_d D U P x y d) : Map_d D x y d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p⟩ := m
  exact p.2.2.1

theoremₛ shift_table (st : Stage Z D N) (a : Arrow_d J N P) (U : M.Domain) :
    ∃ S R, ShiftTable_d D N U P S R := by
  let I := pairs Z
  obtainₛ S, mark := ⟪x ∈ N | ∃ i, rd_entry0_sat_l(i,x,P)⟫
  obtainₛ X, _range, R, fn, graph := ⟪y ∈ N ↦ z |
    ∃ A, kpair_sat_l(z,A,A) ∧ ShiftRow_d(D,U,P,y,A)⟫ using I
  case total =>
    intro y yn
    obtain ⟨_,C,cj⟩ := st.cell yn
    obtainₛ A, read := ⟪t ∈ C | ∃ x d, kpair_sat_l(t,x,d) ∧ ShiftArrow_d(D,U,P,x,y,d)⟫
    obtain ⟨z,k⟩ := I.total A A
    exact ⟨z,A,k,selected_row st yn cj (fun x d => ShiftArrow_d D U P x y d)
      (fun _ _ h => h.leg) read⟩
  case unique =>
    rintro _ _ _ _ ⟨A,d,r⟩ ⟨B,e,s⟩
    obtain rfl := Z.1.eq_of_same_members A B fun t => (r t).trans (s t).symm
    exact kpair_unique_l M Z.1 d e
  refine ⟨S,R,?_,selected_legs Z (ShiftArrow_d D U P) (fun _ _ _ h => h.leg.1)
    (fun _ m => by obtain ⟨_,_,b⟩ := fn.2.2 _ m; exact ⟨_,b⟩)
    (fun _ _ b => ((graph _ _).mp b).2)⟩
  intro x
  refine (mark _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,ix⟩ := h
  exact (a.fn.bound_l ix).2

end InfinitaryCombinatorics.Jensen.MorassTwo
