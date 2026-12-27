import InfinitaryCombinatorics.Constructible.MorassTwoProjectedTwin
import InfinitaryCombinatorics.Constructible.MorassTwoTwinChange
import MorassTwoWindowLaw

/-! # Lifting a cofinal run of paired marked moves

Use the two actual right splits, not a bound on all inherited jumps.
The proof computes the projection and the lifted tower in sequence.
There is no external well-foundedness assumption on the ground model.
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

theoremₛ OpenTower_d.window_lift (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (marked : TwinMarked_d D N U H J P Q A B δ γ) (suc : M.SuccessorOf L H) :
    ∃ V θ ξ R K p q G Y E C F T,
      TwinFront_d (pairs Z) κ D N U H J P Q L V θ ξ R K p q ∧
      M.SuccessorOf G θ ∧ SmallLift_d (pairs Z) κ D U V H θ G L Y E C F T := by
  obtain ⟨V,θ,ξ,R,K,p,q,front⟩ := op.twin_front base root moves marked.1 suc
  have ctx := (projectionAt_iff Z).mp front.1.1
  obtain ⟨G,_,gt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.target
  obtain ⟨Y,E,C,F,T,lift⟩ := (front.1.lift_iff base gt suc).mpr
    (marked.minimum front op.2.2.2.1)
  exact ⟨V,θ,ξ,R,K,p,q,G,Y,E,C,F,T,front,gt,lift⟩

theoremₛ windowLaw_models (h : M.Models ZFC) : M.SatisfiesSentence windowLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoWindowLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  constructor
  · intro ω κ D N U H i a x z σ τ β γ b p s t hw wk reg src
    exact src.twin_window (show Base Z ω κ from ⟨h,hw,wk,reg⟩)
  intro ω κ D N U H J P Q A B δ γ L hw wk reg op
  exact op.window_lift (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ windowLaw_derives : Derives ZFC windowLaw :=
  of_models (.zf .extensionality) fun _ => windowLaw_models

theoremₛ windowLaw_in_L_derives : Derives ZF (inL windowLaw) :=
  in_L _ fun _ h => windowLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
