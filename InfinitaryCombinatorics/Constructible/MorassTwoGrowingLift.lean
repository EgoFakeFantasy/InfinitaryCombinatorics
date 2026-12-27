import InfinitaryCombinatorics.Constructible.MorassTwoTransportLift
import MorassTwoGrowingLaw

/-! # Lifting a chain of partial entrances

Use the same upper panels for every compatible chain. The last
entrance may realize the last outstanding request.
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

theoremₛ CommonPanels_d.growing (panels : CommonPanels_d D θ U H G V R E A)
    (base : Base Z ω κ) (p : OpenTower_d (pairs Z) κ D θ U H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) (ctx : ProgressChain Z D θ i X Q) :
    ∃ F T t, GrowingLimit_d F θ i X Q t ∧
      FrontCompletion_d (pairs Z) κ D θ U H F J T G V A := by
  obtain ⟨F,t,d,c⟩ := ctx.limit base p.2.2.1 p.2.2.2.2.2.1 jt
  obtain ⟨T,v⟩ := panels.complete base p gh d
  exact ⟨F,T,t,c,v⟩

theoremₛ growingLaw_models (h : M.Models ZFC) : M.SatisfiesSentence growingLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoGrowingLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ hw wk reg
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ src leg
    exact src.grow_gap base leg
  intro _ _ _ _ _ _ p root moves jt gh
  obtain ⟨V,R,E,A,c⟩ := p.common_panels root moves gh
  exact ⟨V,R,E,A,c,fun _ _ _ m => c.growing base p jt gh ((progressChain_iff Z).mp m)⟩

theoremₛ growingLaw_derives : Derives ZFC growingLaw :=
  of_models (.zf .extensionality) fun _ => growingLaw_models

theoremₛ growingLaw_in_L_derives : Derives ZF (inL growingLaw) :=
  in_L _ fun _ h => growingLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
