import InfinitaryCombinatorics.Constructible.MorassTwoClockLaw
import MorassTwoClockCutLaw

/-! # One tower realizing both families of marks

The clock theorem supplies the tower and all of its pullbacks.
The extra table of endpoints and its cut traces live on the same levels.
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

theoremₛ clock_cut_spectrum (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (og : M.IsOrdinal γ) :
    M.mem γ θ ↔ ∃ F V ξ g q d, LateTop_d (pairs Z) κ θ γ F V ξ g q d ∧
      ∀ Γ C, TerminalPlan_d κ θ γ Γ C →
        ∃ p t R, TimedPlan_d C κ γ F ξ d q p t R ∧
          ClockRefinement_d (pairs Z) C κ F ξ d q p := by
  constructor
  · intro small
    obtain ⟨_,_,_,_,_,_,top,_,family⟩ := (clock_tower_iff base ht og).mp small
    refine ⟨_,_,_,_,_,_,top,?_⟩
    intro Γ C plan
    obtain ⟨_,_,_,run⟩ := family _ _ plan
    exact ⟨_,_,_,run,top.refine_clock ht.1 plan run.1⟩
  rintro ⟨_,_,_,_,_,_,top,_⟩
  exact (late_top_iff base ht og).mpr ⟨_,_,_,_,_,_,top⟩

theoremₛ clockCutLaw_models (h : M.Models ZFC) : M.SatisfiesSentence clockCutLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoClockCutLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht γ og
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ top => top.refine_clock ht.1,clock_cut_spectrum base ht og⟩

theoremₛ clockCutLaw_derives : Derives ZFC clockCutLaw :=
  of_models (.zf .extensionality) fun _ => clockCutLaw_models

theoremₛ clockCutLaw_in_L_derives : Derives ZF (inL clockCutLaw) :=
  in_L _ fun _ h => clockCutLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
