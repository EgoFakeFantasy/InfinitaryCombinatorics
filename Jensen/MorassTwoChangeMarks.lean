import MorassTwoShiftMatch

/-! # Exact transfer of gaps through a square of markings

The two horizontal arrows are the abstract comparison and the action
on the actual labels. Besides commutation we require the pullback
property and equality of the two gap sets through the old marking.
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

set_predicate MarkChange_d / morassTwoMarkChange_m (t f g m) in M :=
  ⟪(∀ i x z y, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(i,z,t) →
      rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g)) ∧
    (∀ x z y, rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g) →
      ∃ i, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,z,t)) ∧
    FitsMarks_d(m,f,t) ∧
    ∀ x, ArrowGap_d(m,x) → ∃ i, rd_entry0_sat_l(i,x,f) ∧ ArrowGap_d(t,i)⟫

set_predicate CutImage_d / morassTwoCutImage_m (t f X) in M :=
  ⟪∀ x, x ∈ X ↔ ∃ i, rd_entry0_sat_l(i,x,f) ∧ ArrowGap_d(t,i)⟫

theoremₛ cut_image (Z : M.Models ZF) (a : Arrow_d σ u f) (t : M.Domain) :
    ∃ X, M.MemberSubset X u ∧ CutImage_d t f X := by
  obtainₛ X, read := ⟪x ∈ u | ∃ i, rd_entry0_sat_l(i,x,f) ∧ ArrowGap_d(t,i)⟫
  refine ⟨X,fun _ h => ((read _).mp h).1,?_⟩
  intro x
  refine (read _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,e,_⟩ := h
  exact (a.fn.bound_l e).2

theoremₛ AllMarks_d.change (all : AllMarks_d u w α m) (os : M.IsOrdinal σ)
    (ob : M.IsOrdinal β) (sub : M.MemberSubset β α)
    (af : Arrow_d σ u f) (at' : Arrow_d σ β t)
    (p : CutImage_d t f X) (e : ExactCuts_d X m) :
    ∃ g, Arrow_d β w g ∧ MarkChange_d t f g m := by
  have fits : FitsMarks_d m f t :=
    fun i _ ix l => (e _).mpr ((p _).mpr ⟨i,ix,l⟩)
  have a := all.2 _ _ _ _ os ob sub af at'
  obtain ⟨g,c⟩ := a.1.mp fits
  exact ⟨g,c.1,c.2.1,a.2 _ c,fits,fun _ h => (p _).mp ((e _).mp h)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
