import InfinitaryCombinatorics.Constructible.MorassTwoLinkedLift
import MorassTwoShiftLaw

/-! # One moving level and the resulting lift

Complete the projected diagram and extract the horizontal transport
from the old upper legs before asking for a guide. The test applies to
every choice of the successor of the computed projected width.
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

theoremₛ OpenTower_d.shift_test (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (shift : Shift_d U H N J P) (suc : M.SuccessorOf L H) :
    ∃ V θ X K p S R, ShiftTest_d (pairs Z) κ D N U H J P L V θ X K p S R := by
  obtain ⟨V,θ,X,K,p,e⟩ := op.shift_front base root moves shift suc
  have ctx := (projectionAt_iff Z).mp e.1.1
  have n := op.2.2.2.1
  have one := e.2.2.2.2.1
  have anc := e.2.2.2.2.2.1
  obtain ⟨S,R,tab⟩ := shift_table ctx.low shift.1.1 U
  have rows := shift.fold (ctx.along anc) n e.2.2.2.2.2.2.1 tab
  have chain : Fold Z D N U V H p J S R := ⟨ctx.along anc,rows⟩
  refine ⟨V,θ,X,K,p,S,R,e,tab,rows,?_⟩
  intro G gt
  rw [← chain.guide_iff,← e.1.single_lift_iff base n gt suc e.2.1 one anc]
  constructor
  · rintro ⟨Q,E,A,F,T,h⟩
    exact ⟨Q,E,A,F,T,h,fun _ bn b => h.linked ctx anc rows b bn⟩
  rintro ⟨Q,E,A,F,T,h,_⟩
  exact ⟨Q,E,A,F,T,h⟩

theoremₛ shiftLaw_models (h : M.Models ZFC) : M.SatisfiesSentence shiftLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoShiftLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H J P L hw wk reg op
  exact op.shift_test (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ shiftLaw_derives : Derives ZFC shiftLaw :=
  of_models (.zf .extensionality) fun _ => shiftLaw_models

theoremₛ shiftLaw_in_L_derives : Derives ZF (inL shiftLaw) :=
  in_L _ fun _ h => shiftLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
