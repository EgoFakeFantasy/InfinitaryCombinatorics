import InfinitaryCombinatorics.Constructible.MorassTwoProjectedShift
import MorassTwoTwinShiftLaw

/-! # Completing the projection along two cofinal tracks

Produce the new projection before making any assumptions about vertical
well-foundedness. At this particular projection the two tests are both
necessary and sufficient for a lift.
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

theoremₛ OpenTower_d.twin_test (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (shift : TwinShift_d U H N J P Q) (suc : M.SuccessorOf L H) :
    ∃ V θ ξ X K p q S R, TwinTest_d (pairs Z) κ D N U H J P Q L V θ ξ X K p q S R := by
  obtain ⟨V,θ,ξ,X,K,p,q,e⟩ := op.twin_front base root moves shift suc
  have ctx := (projectionAt_iff Z).mp e.1.1
  have n := op.2.2.2.1
  have lim := e.2.2.2
  have anc := lim.2.2.2.1
  obtain ⟨S,R,tab⟩ := shift_table ctx.low shift.1.1 U
  have c := ctx.along anc
  have run := shift.pivots ⟨c.low,c.ord,c.up,c.bound⟩
  have rows := run.fold c n lim.2.2.2.2.2.1 tab
  have chain : Fold Z D N U V H p J S R := ⟨c,rows⟩
  have test := ctx.twin_iff n e.2.1 lim
  refine ⟨V,θ,ξ,X,K,p,q,S,R,e,tab,rows,test,?_⟩
  intro G gt
  rw [← chain.guide_iff,← test,← e.1.lift_iff base gt suc]
  constructor
  · rintro ⟨Y,E,A,F,T,h⟩
    exact ⟨Y,E,A,F,T,h,fun _ bn b => h.linked ctx anc rows b bn⟩
  rintro ⟨Y,E,A,F,T,h,_⟩
  exact ⟨Y,E,A,F,T,h⟩

theoremₛ twinShiftLaw_models (h : M.Models ZFC) : M.SatisfiesSentence twinShiftLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTwinShiftLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H J P Q L hw wk reg op
  exact op.twin_test (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ twinShiftLaw_derives : Derives ZFC twinShiftLaw :=
  of_models (.zf .extensionality) fun _ => twinShiftLaw_models

theoremₛ twinShiftLaw_in_L_derives : Derives ZF (inL twinShiftLaw) :=
  in_L _ fun _ h => twinShiftLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
