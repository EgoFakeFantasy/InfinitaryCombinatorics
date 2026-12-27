import InfinitaryCombinatorics.Constructible.MorassTwoFreeFront
import MorassTwoTransportLift

/-! # Simultaneous upper and lower completion at a proper limit

Every admissible transport produces a common family of terminal
arrows. The resulting upper table can be used with all of them.
The bound on each entire row is a separate hypothesis from the
condition on omitted points.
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

theoremₛ CommonPanels_d.transport (panels : CommonPanels_d D θ U H G V Q E A)
    (base : Base Z ω κ) (p : OpenTower_d (pairs Z) κ D θ U H)
    (jt : M.SuccessorOf J θ) (gh : M.SuccessorOf G H) (ctx : Transport Z D θ S R)
    (frozen : FrozenGaps_d S R) (bounds : RowBounds_d D S R) :
    ∃ F B T, TransportEnd_d κ D θ S R J F B ∧ LimitBehavior_d D θ S R F B ∧
      FrontCompletion_d (pairs Z) κ D θ U H F J T G V A := by
  have tk := p.2.2.1
  have width := p.2.2.2.2.2.1
  obtain ⟨F,B,r⟩ := ctx.realize base tk width frozen bounds jt
  obtain ⟨T,v⟩ := panels.complete base p gh r.1
  exact ⟨F,B,T,r,(r.completed ctx).behavior frozen,v⟩

theoremₛ transportLift_models (h : M.Models ZFC) : M.SatisfiesSentence transportLift := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTransportLift_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D θ U H J G hw wk reg p root moves jt gh
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  obtain ⟨V,Q,E,A,c⟩ := p.common_panels root moves gh
  exact ⟨V,Q,E,A,c,fun _ _ v => c.transport base p jt gh ((transport_iff Z).mp v)⟩

theoremₛ transportLift_derives : Derives ZFC transportLift :=
  of_models (.zf .extensionality) fun _ => transportLift_models

theoremₛ transportLift_in_L_derives : Derives ZF (inL transportLift) :=
  in_L _ fun _ h => transportLift_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
