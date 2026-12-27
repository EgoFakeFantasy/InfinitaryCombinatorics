import InfinitaryCombinatorics.Constructible.MorassTwoChange
import MorassTwoChangeLimit

/-! # Simultaneous completion of marked shifts

Extend all the old upper and lower comparisons into a single
physical tower. The ordinal used to mark the limit can be any
internally covered ordinal.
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

theoremₛ OpenTower_d.change_limit (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (od : M.IsOrdinal δ) (cone : MarkCone_d D N U H J P A δ) :
    ∃ F T h, ChangeLimit_d (pairs Z) κ D N U H P A δ F T h := by
  obtain ⟨_,_,lh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) op.2.1.1
  obtain ⟨_,_,_,_,_,_,_,s⟩ := op.shift_test base root moves cone.shift lh
  exact s.close_marks base.ord od cone

theoremₛ changeLimitLaw_models (h : M.Models ZFC) : M.SatisfiesSentence changeLimitLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoChangeLimitLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H J P A δ hw wk reg op
  exact op.change_limit (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ changeLimitLaw_derives : Derives ZFC changeLimitLaw :=
  of_models (.zf .extensionality) fun _ => changeLimitLaw_models

theoremₛ changeLimitLaw_in_L_derives : Derives ZF (inL changeLimitLaw) :=
  in_L _ fun _ h => changeLimitLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
