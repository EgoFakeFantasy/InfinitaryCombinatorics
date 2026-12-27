import InfinitaryCombinatorics.Constructible.MorassTwoAnchorBuild
import InfinitaryCombinatorics.Constructible.MorassTwoRailLaw
import MorassTwoAnchorLaw

/-! # The exact spectrum of marks with a horizontal gap

The second move of the tower supplies a gap at every mark.
Conversely an embedding into the first width of this tower already
bounds the order type of the marks by the successor cardinal.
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

variable {Γ : M.Domain}

theoremₛ TerminalPlan_d.anchor (plan : TerminalPlan_d κ θ γ Γ B)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ F V ξ g q d, AnchoredDiagram_d (pairs Z) κ θ B F V ξ g q d := by
  obtain ⟨_,_,_,_,_,seq,tab,old⟩ := plan.2.1.anchor_run base
  obtain ⟨_,_,_,_,_,cap⟩ := plan.finish_pair plan base ht seq tab
  obtain ⟨_,d⟩ := cap.anchor_path base (base.next ht).2 plan seq.run old
  obtain ⟨_,book⟩ := cap.rungs ht.1 base.lim plan plan seq.run
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,seq,tab,old,cap,book,d⟩

theoremₛ anchor_top_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (og : M.IsOrdinal γ) :
    M.mem γ θ ↔ ∃ F V ξ g q d, AnchorTop_d (pairs Z) κ θ γ F V ξ g q d := by
  constructor
  · intro gt
    obtain ⟨_,_,plan⟩ := terminal_plan base ht gt
    obtain ⟨_,_,_,_,_,_,p⟩ := plan.anchor base ht
    exact ⟨_,_,_,_,_,_,p.top plan⟩
  rintro ⟨_,_,_,_,_,_,p,_⟩
  exact (p.small (base.next ht).2 og og).1

theoremₛ anchorLaw_models (h : M.Models ZFC) : M.SatisfiesSentence anchorLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAnchorLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨fun _ _ _ p => p.anchor base ht,fun _ => anchor_top_iff base ht⟩

theoremₛ anchorLaw_derives : Derives ZFC anchorLaw :=
  of_models (.zf .extensionality) fun _ => anchorLaw_models

theoremₛ anchorLaw_in_L_derives : Derives ZF (inL anchorLaw) :=
  in_L _ fun _ h => anchorLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
