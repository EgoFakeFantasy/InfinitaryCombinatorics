import InfinitaryCombinatorics.Constructible.MorassTwoSparseLift
import MorassTwoRowIntervalLaw

/-! # A small lift from comparisons on selected intervals

The witnesses include the actual extension. Retain the regularity
and successor hypotheses of the original small lift.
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

theoremₛ SmallStart_d.interval_lift (start : SmallStart_d (pairs Z) κ D N U V H L θ)
    (base : Base Z ω κ) (ln : M.IsLimitOrdinal N) (test : RowIntervals_d D U V H θ)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) :
    ∃ R E A F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T :=
  (start.lift_iff base jt gh).mpr (((projectionAt_iff Z).mp start.1).all_intervals ln test)

theoremₛ intervalLiftLaw_models (h : M.Models ZFC) : M.SatisfiesSentence intervalLiftLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoIntervalLiftLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U V H L θ J G hw wk reg start
  exact start.interval_lift (Z := Z) ⟨h,hw,wk,reg⟩

theoremₛ intervalLiftLaw_derives : Derives ZFC intervalLiftLaw :=
  of_models (.zf .extensionality) fun _ => intervalLiftLaw_models

theoremₛ intervalLiftLaw_in_L_derives : Derives ZF (inL intervalLiftLaw) :=
  in_L _ fun _ h => intervalLiftLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
