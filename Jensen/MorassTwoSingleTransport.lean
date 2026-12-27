import MorassTwoFilterLegs

/-! # An internal table of the prescribed level maps

The input maps are filtered out of existing rows. This construction
uses separation and functional replacement, even when the set of
selected stages is uncountable in the model.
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

set_predicate MotionRow_d / morassTwoMotionRow_m (V P j A) in M :=
  ⟪∀ t, t ∈ A ↔ ∃ i f, kpair_sat_l(t,i,f) ∧ MovesOne_d(V,P,i,j,f)⟫

theoremₛ motion_table (st : Stage Z V H) (P : M.Domain) : ∃ R, MotionTable_d V H P R := by
  let I := pairs Z
  obtainₛ X, _range, R, fn, graph := ⟪j ∈ H ↦ z |
    ∃ A, kpair_sat_l(z,A,A) ∧ MotionRow_d(V,P,j,A)⟫ using I
  case total =>
    intro j jh
    obtain ⟨_,C,cj⟩ := st.cell jh
    obtainₛ A, read := ⟪t ∈ C | ∃ i f, kpair_sat_l(t,i,f) ∧ MovesOne_d(V,P,i,j,f)⟫
    obtain ⟨z,k⟩ := I.total A A
    exact ⟨z,A,k,selected_row st jh cj (fun i f => MovesOne_d V P i j f)
      (fun _ _ h => h.1) read⟩
  case unique =>
    rintro _ _ _ _ ⟨A,d,r⟩ ⟨B,e,s⟩
    obtain rfl := Z.1.eq_of_same_members A B fun t => (r t).trans (s t).symm
    exact kpair_unique_l M Z.1 d e
  exact ⟨R,selected_legs Z (MovesOne_d V P) (fun _ _ _ h => h.1.1)
    (fun _ m => by obtain ⟨_,_,a⟩ := fn.2.2 _ m; exact ⟨_,a⟩)
    (fun _ _ a => ((graph _ _).mp a).2)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
