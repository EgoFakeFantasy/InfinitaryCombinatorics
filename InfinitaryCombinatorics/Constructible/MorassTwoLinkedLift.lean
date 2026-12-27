import InfinitaryCombinatorics.Constructible.MorassTwoSparseLift
import MorassTwoFoldLift

/-! # A single horizontal test for a linked lift

The test at the first new coordinate uses ordinary horizontal paths.
It returns the original transport registry on the actual lifted diagram,
so all ordinal marks can be read on that diagram.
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

theoremₛ SmallStart_d.fold_lift_iff (start : SmallStart_d (pairs Z) κ D N U V H L θ)
    (base : Base Z ω κ) (bn : M.SuccessorOf C N) (gt : M.SuccessorOf G θ)
    (wh : M.SuccessorOf W H) (arrows : LimitArrows_d V H Y X B) (one : OneJumpValue_d B N)
    (anc : Ancestors_d V H N p) (rows : FoldRows_d D U H p N J S R)
    (bounds : RowBounds_d D S R) :
    (∃ α A, OrderGuide_d D S R α A) ↔ ∃ Q E A F T K,
      SmallLift_d (pairs Z) κ D U V H θ G W Q E A F T ∧ LinkedRow_d κ D U p N J S R C F Q K := by
  have ctx := (projectionAt_iff Z).mp start.1
  have chain : Fold Z D N U V H p J S R := ⟨ctx.along anc,rows⟩
  rw [← chain.guide_iff,← start.single_lift_iff base chain.line.lim gt wh arrows one anc]
  constructor
  · rintro ⟨Q,E,A,F,T,h⟩
    obtain ⟨K,d⟩ := h.linked ctx anc rows bounds bn
    exact ⟨Q,E,A,F,T,K,h,d⟩
  rintro ⟨Q,E,A,F,T,_,h,_⟩
  exact ⟨Q,E,A,F,T,h⟩

theoremₛ foldLift_models (h : M.Models ZFC) : M.SatisfiesSentence foldLift := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFoldLift_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U V H L θ C G W p J S R Y X B hw wk reg start
  exact start.fold_lift_iff (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ foldLift_derives : Derives ZFC foldLift :=
  of_models (.zf .extensionality) fun _ => foldLift_models

theoremₛ foldLift_in_L_derives : Derives ZF (inL foldLift) :=
  in_L _ fun _ h => foldLift_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
