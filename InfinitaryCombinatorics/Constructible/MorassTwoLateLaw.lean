import InfinitaryCombinatorics.Constructible.MorassTwoLateBuild

/-! # Object proofs of the late gap theorem

Apply the terminal construction over ZFC and then relativize to L.
All cofinality assertions are internal to the indicated universe.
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

theoremₛ lateGapLaw_models (h : M.Models ZFC) : M.SatisfiesSentence lateGapLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLateGapLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨fun _ _ _ p => p.anchor_late base ht,fun _ => late_top_iff base ht⟩

theoremₛ lateGapLaw_derives : Derives ZFC lateGapLaw :=
  of_models (.zf .extensionality) fun _ => lateGapLaw_models

theoremₛ lateGapLaw_in_L_derives : Derives ZF (inL lateGapLaw) :=
  in_L _ fun _ h => lateGapLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
