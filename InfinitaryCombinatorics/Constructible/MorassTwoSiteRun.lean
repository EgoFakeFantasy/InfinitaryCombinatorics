import InfinitaryCombinatorics.Constructible.MorassTwoForest
import MorassTwoSiteLaw

/-! # Transfinite realization of marked ordinal diagrams

The input specifies only ordinals and their coherent comparisons,
apart from the starting marked tower. Each successor is built by the
change construction. At a limit the previous stages themselves give
the marked cone, including when the limit has countable cofinality.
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

variable {Γ Λ : M.Domain}

theoremₛ OrdinalPlan_d.realize (plan : OrdinalPlan_d κ Γ B) (base : Base Z ω κ)
    (init : InitialSite_d (pairs Z) κ B Γ D U i x f) :
    ∃ P, SiteSequence_d (pairs Z) κ B D U i x f Γ P :=
  (plan.forest Z).realize base init

theoremₛ siteLaw_models (h : M.Models ZFC) : M.SatisfiesSentence siteLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSiteLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ Γ B D U i x g hw wk reg plan init
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  obtain ⟨P,r⟩ := plan.realize base init
  refine ⟨P,r,?_⟩
  rintro rfl
  exact r.run.complete base plan

theoremₛ siteLaw_derives : Derives ZFC siteLaw :=
  of_models (.zf .extensionality) fun _ => siteLaw_models

theoremₛ siteLaw_in_L_derives : Derives ZF (inL siteLaw) :=
  in_L _ fun _ h => siteLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
