import InfinitaryCombinatorics.Constructible.MorassTwoPairTop
import MorassTwoRailLaw

/-! # Realizing the full horizontal limit in the two-cone construction

The family at the last pair is the union of images of the earlier
families. The same statement holds at every intervening limit site.
The internal table records when each map first appears.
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

variable {Γ Λ : M.Domain}

theoremₛ TerminalPlan_d.horizontal_limit (one : TerminalPlan_d κ θ δ Γ B)
    (two : TerminalPlan_d κ θ γ Λ C) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    ∃ a P E T F V ξ g q R, PairSequence_d (pairs Z) κ B C a κ P ∧
      PairTable_d (pairs Z) κ κ B C P E T ∧ PairCap_d (pairs Z) κ θ B C P E T F V ξ g q ∧
      FinalRungs_d κ B C P F V ξ g q R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,seq,tab,cap⟩ := one.build_pair two base ht
  obtain ⟨_,book⟩ := cap.rungs ht.1 base.lim one two seq.run
  exact ⟨_,_,_,_,_,_,_,_,_,_,seq,tab,cap,book⟩

theoremₛ horizontalLimitLaw_models (h : M.Models ZFC) : M.SatisfiesSentence horizontalLimitLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoHorizontalLimitLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht δ γ Γ Λ B C one two
  exact one.horizontal_limit two ⟨h,hw,wk,reg⟩ ht

theoremₛ horizontalLimitLaw_derives : Derives ZFC horizontalLimitLaw :=
  of_models (.zf .extensionality) fun _ => horizontalLimitLaw_models

theoremₛ horizontalLimitLaw_in_L_derives : Derives ZF (inL horizontalLimitLaw) :=
  in_L _ fun _ h => horizontalLimitLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
