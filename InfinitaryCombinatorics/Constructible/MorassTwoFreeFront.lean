import InfinitaryCombinatorics.Constructible.MorassTwoSmallLift
import MorassTwoCoherentFront

/-! # Completion over a prescribed lower limit row

The upper atlas is independent of the last lower row. After that
row is fixed, the reduced upper family works for every admissible
continuous projection, including their different presentations.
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

theoremₛ CommonPanels_d.complete (c : CommonPanels_d D θ U H G V R E A)
    (base : Base Z ω κ) (p : OpenTower_d (pairs Z) κ D θ U H)
    (gh : M.SuccessorOf G H) (front : LowerFront_d κ D θ F J) :
    ∃ T, FrontCompletion_d (pairs Z) κ D θ U H F J T G V A := by
  obtain ⟨jt,d,copy,n⟩ := front
  obtain ⟨T,h⟩ := (c.start p).end_over base jt gh c.2.2.1 d (c.align copy) n
  exact ⟨T,c.finish base h⟩

theoremₛ OpenTower_d.free_front (p : OpenTower_d (pairs Z) κ D θ U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (gh : M.SuccessorOf G H) :
    ∃ V R E A, CommonPanels_d D θ U H G V R E A ∧
      ∀ F J, LowerFront_d κ D θ F J →
        ∃ T, FrontCompletion_d (pairs Z) κ D θ U H F J T G V A := by
  obtain ⟨V,R,E,A,c⟩ := p.common_panels root moves gh
  exact ⟨V,R,E,A,c,fun _ _ => c.complete base p gh⟩

theoremₛ freeFrontLaw_models (h : M.Models ZFC) : M.SatisfiesSentence freeFrontLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFreeFrontLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D θ U H G hw wk reg p
  exact p.free_front (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ freeFrontLaw_derives : Derives ZFC freeFrontLaw :=
  of_models (.zf .extensionality) fun _ => freeFrontLaw_models

theoremₛ freeFrontLaw_in_L_derives : Derives ZF (inL freeFrontLaw) :=
  in_L _ fun _ h => freeFrontLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
