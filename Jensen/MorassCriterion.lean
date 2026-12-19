import MorassWidth

/-! # Eliminating the map-counting clause

This is a criterion for an individual diagram, with its actual arrow
graphs unchanged. The final width is arbitrary in this lemma. The
existence sentence separately requires the Hartogs number.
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

set_predicate Frame_d / frame_m (κ θ D) in M :=
  ⟪(∃ h, Formula.satisfies_isSuccessor_iff(h,κ) ∧ Diagram_d(D,h)) ∧
    (∀ j ∈ κ, ∀ w A, Cell_d(D,j,w,A) → w ∈ κ) ∧ ∃ A, Cell_d(D,κ,θ,A)⟫

theoremₛ frame_iff (base : Base Z ω κ) :
    Frame_d κ θ D ↔ Simplified_d (pairs Z) κ θ D := by
  constructor
  · rintro ⟨⟨h,s,d⟩,width,A,last⟩
    exact d.simplified base s width last
  rintro ⟨d,width,last⟩
  exact ⟨d,fun j jk w A c => (width _ jk _ _ c).1,last⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Criterion_d / criterion_m () in M using I :=
  ⟪∀ ω κ θ D, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → (Frame_d(κ,θ,D) ↔ Simplified_d(κ,θ,D))⟫

def criterion : Sentence := ⟨criterion_m,criterion_m_freeClosed⟩

theoremₛ criterion_models (H : M.Models ZFC) : M.SatisfiesSentence criterion := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (criterion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ D hw wk reg
  exact frame_iff ⟨H,hw,wk,reg⟩

theoremₛ criterion_derives : Derives ZFC criterion :=
  of_models (.zf .extensionality) fun _ => criterion_models

theoremₛ criterion_in_L_derives : Derives ZF (inL criterion) :=
  in_L _ fun _ h => criterion_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
