import InfinitaryCombinatorics.Constructible.MorassTwoGapTransport
import InfinitaryCombinatorics.Constructible.MorassTwoJumpLift
import MorassTwoExposureTest

/-! # Lifts with restricted jump values

In particular, a single possible jump value in the registry reduces
the lifting problem to the column order on one ancestor path.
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

theoremₛ SmallStart_d.single_lift_iff (start : SmallStart_d (pairs Z) κ D N U V H L θ)
    (base : Base Z ω κ) (ln : M.IsLimitOrdinal N) (jt : M.SuccessorOf J θ)
    (gh : M.SuccessorOf G H) (arrows : LimitArrows_d V H S Q K)
    (one : OneJumpValue_d K e) (anc : Ancestors_d V H e p) :
    (∃ R E A F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T) ↔ ColumnMin_d D U p :=
  (start.lift_iff base jt gh).trans (((projectionAt_iff Z).mp start.1).single_iff ln arrows one anc)

theoremₛ exposureTest_models (h : M.Models ZFC) : M.SatisfiesSentence exposureTest := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoExposureTest_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U V H L θ J G hw wk reg start ln jt gh
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  have ctx := (projectionAt_iff Z).mp start.1
  have test := start.lift_iff base jt gh
  exact ⟨test.trans (ctx.exposed_iff ln),fun _ cov => test.trans (ctx.sparse_iff ln cov),
    fun _ _ _ _ _ => start.single_lift_iff base ln jt gh⟩

theoremₛ exposureTest_derives : Derives ZFC exposureTest :=
  of_models (.zf .extensionality) fun _ => exposureTest_models

theoremₛ exposureTest_in_L_derives : Derives ZF (inL exposureTest) :=
  in_L _ fun _ h => exposureTest_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
