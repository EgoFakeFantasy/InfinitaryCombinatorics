import InfinitaryCombinatorics.Constructible.MorassTwoResetEnd

/-! # Reset lifts in the object language

The exact test uses well-ordering of the columns internally. The
bounded-sequence corollary needs ZFC in the model. In either case
one may specify the lower extension before building the upper row.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ reset_end (resets : ResetsAt_d V H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (h : InducedLimit_d D U V H θ R E A) (d : Diagram_d F J) (cp : Copies_d θ E F) :
    ∃ T, ProjectedEnd_d F U V A H θ J G T :=
  (ctx.over h jt d cp).extend_top resets jt gh

theoremₛ reset_lift (resets : ResetsAt_d V H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H)
    (h : InducedLimit_d D U V H θ R E A) :
    ∃ F T, ResetLift_d D U V H θ J G R E A F T := by
  have st : Stage Z E θ := ⟨ctx.target,h.2.2.2.1⟩
  obtain ⟨F,row,u⟩ := direct_row st (ctx.target_limit resets) jt
  obtain ⟨T,z⟩ := ctx.reset_end resets jt gh h u.diag (row.copy Z ctx.target).same
  exact ⟨F,T,h,row,u.diag,z⟩

theoremₛ reset_iff (resets : ResetsAt_d V H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) :
    (∃ R E A F T, ResetLift_d D U V H θ J G R E A F T) ↔ AllMin_d D U V H θ := by
  rw [← ctx.induce_iff]
  refine ⟨fun ⟨_,_,_,_,_,h,_⟩ => ⟨_,_,_,h⟩,?_⟩
  rintro ⟨_,_,_,h⟩
  exact ⟨_,_,_,ctx.reset_lift resets jt gh h⟩

theoremₛ reset_bounded (choice : M.Models ZFC) (hw : M.IsOmega ω)
    (bound : BoundedOmega_d ω H) (resets : ResetsAt_d V H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) :
    ∃ R E A F T, ResetLift_d D U V H θ J G R E A F T := by
  obtain ⟨_,_,_,h⟩ := ctx.induce_bounded choice hw bound
  exact ⟨_,_,_,ctx.reset_lift resets jt gh h⟩

end LimitProjection

theoremₛ resetLaw_models (Z : M.Models ZF) : M.SatisfiesSentence resetLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoResetLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ J G h r jt gh
  have ctx := (projectionAt_iff Z).mp h
  exact ⟨ctx.target_limit r,ctx.reset_iff r jt gh,fun _ _ _ _ => ctx.reset_end r jt gh⟩

theoremₛ resetLaw_derives : Derives ZF resetLaw :=
  of_models .extensionality fun _ => resetLaw_models

theoremₛ resetLaw_in_L_derives : Derives ZF (inL resetLaw) :=
  in_L _ fun _ h => resetLaw_models (lZF h)

theoremₛ boundedResetLaw_models (h : M.Models ZFC) : M.SatisfiesSentence boundedResetLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoBoundedResetLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω D N U V H L θ J G hw b t r jt gh
  exact ((projectionAt_iff Z).mp t).reset_bounded h hw b r jt gh

theoremₛ boundedResetLaw_derives : Derives ZFC boundedResetLaw :=
  of_models (.zf .extensionality) fun _ => boundedResetLaw_models

theoremₛ boundedResetLaw_in_L_derives : Derives ZF (inL boundedResetLaw) :=
  in_L _ fun _ h => boundedResetLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
