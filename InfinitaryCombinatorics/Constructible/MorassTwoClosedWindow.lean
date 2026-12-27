import InfinitaryCombinatorics.Constructible.MorassTwoWindowLift
import MorassTwoClosedLaw

/-! # Closing a cofinal marked pair through a limit

Apply the two-window lift once. Both terminal marks are defined from
its column ranks, and the input comparisons are recovered along the
same terminal legs.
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

theoremₛ OpenTower_d.twin_limit (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (marks : TwinMarked_d D N U H J P Q A B δ γ)
    (left : MarksOnto_d P A δ) (right : MarksOnto_d Q B γ) :
    ∃ F T ξ g h, TwinLimit_d (pairs Z) κ D N U H P Q A B δ γ F T ξ g h := by
  obtain ⟨_,_,lh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) op.2.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fr,_,lift⟩ := op.window_lift base root moves marks lh
  obtain ⟨_,_,_,_,_,_,_,_,cof,_⟩ := op
  obtain ⟨g,h,out⟩ := fr.finish base.ord cof marks left right lift
  exact ⟨_,_,_,g,h,out⟩

theoremₛ twinLimitLaw_models (h : M.Models ZFC) : M.SatisfiesSentence twinLimitLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTwinLimitLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H J P Q A B δ γ hw wk reg op
  exact op.twin_limit (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ twinLimitLaw_derives : Derives ZFC twinLimitLaw :=
  of_models (.zf .extensionality) fun _ => twinLimitLaw_models

theoremₛ twinLimitLaw_in_L_derives : Derives ZF (inL twinLimitLaw) :=
  in_L _ fun _ h => twinLimitLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
