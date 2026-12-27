import MorassTwoRoomLaw

/-! # The suborder carried through an actual gap

A path counts only if it follows the selected arrows
from the source of the gap onward. A value on a path
before it follows those arrows does not qualify.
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

set_predicate GapRider_d / morassTwoGapRider_m (D θ S R p) in M :=
  ⟪∃ i j f x, Rider_d(D,θ,S,R,i,p) ∧ j ∈ S ∧ Map_d(R,i,j,f) ∧
    rd_entry0_sat_l(i,x,p) ∧ ArrowGap_d(f,x)⟫

set_predicate GapRiderMin_d / morassTwoGapRiderMin_m (D θ S R) in M :=
  ⟪∀ A, (∀ p ∈ A, GapRider_d(D,θ,S,R,p)) → (∃ p, p ∈ A) →
    ∃ p ∈ A, ∀ q ∈ A, UnderPath_d(D,p,q)⟫

set_predicate AboveRider_d / morassTwoAboveRider_m (D A p) in M :=
  ⟪∃ q ∈ A, UnderPath_d(D,q,p)⟫

set_predicate LeastRider_d / morassTwoLeastRider_m (D θ S R A i p) in M :=
  ⟪Rider_d(D,θ,S,R,i,p) ∧ AboveRider_d(D,A,p) ∧
    ∀ q, Rider_d(D,θ,S,R,i,q) → AboveRider_d(D,A,q) → UnderPath_d(D,p,q)⟫

theoremₛ GapRider_d.carried (h : GapRider_d D θ S R p) : Carried_d D θ S R p := by
  obtain ⟨i,_,_,_,d,_⟩ := h
  exact ⟨i,d⟩

theoremₛ CarrierMin_d.gaps (least : CarrierMin_d D θ S R) : GapRiderMin_d D θ S R :=
  fun _ all => least _ (fun _ p => (all _ p).carried)

theoremₛ path_antisymm (d : Limit Z D θ) (a : Path_d D θ p) (b : Path_d D θ q)
    (pq : UnderPath_d D p q) (qp : UnderPath_d D q p) : p = q := by
  rcases pq with e|l
  · exact e
  rcases qp with e|r
  · exact e.symm
  exact (d.asymm a b l r).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
