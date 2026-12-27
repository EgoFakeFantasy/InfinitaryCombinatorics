import InfinitaryCombinatorics.Constructible.MorassTwoCommonFactor
import MorassTwoGuideLimit

/-! # Completed rows with moving marks

The existence test and the common completion are evaluated in the
same internal diagram. The choice theorem is used in L via its ZFC proof.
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

theoremₛ guideLimit_models (h : M.Models ZFC) : M.SatisfiesSentence guideLimit := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoGuideLimit_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D θ S R J hw wk reg tk width t bounds jt
  exact ((transport_iff Z).mp t).marked_iff (show Base Z ω κ from ⟨h,hw,wk,reg⟩)
    tk width bounds jt

theoremₛ guideLimit_derives : Derives ZFC guideLimit :=
  of_models (.zf .extensionality) fun _ => guideLimit_models

theoremₛ guideLimit_in_L_derives : Derives ZF (inL guideLimit) :=
  in_L _ fun _ h => guideLimit_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
