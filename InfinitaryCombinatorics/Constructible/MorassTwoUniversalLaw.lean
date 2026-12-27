import InfinitaryCombinatorics.Constructible.MorassTwoAnchorLaw
import MorassTwoUniversalLaw

/-! # All prescribed embeddings in one terminal row

Build the large diagram once. The anchor construction depends on
this diagram alone. Restrictions of it give all smaller diagrams,
and all terminal comparisons take place on one horizontal map.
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

theoremₛ universal_row_iff (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (og : M.IsOrdinal γ) :
    M.mem γ θ ↔ ∃ Γ C F V ξ g q d v, UniversalRow_d (pairs Z) κ θ γ Γ C F V ξ g q d v := by
  constructor
  · intro gt
    obtain ⟨_,_,full⟩ := full_plan base ht gt
    obtain ⟨_,_,_,_,_,_,a⟩ := full.1.anchor base ht
    obtain ⟨_,h⟩ := (a.top full.1).universal ht.1 og
    exact ⟨_,_,_,_,_,_,_,_,_,full,a,h⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,full,a,_⟩
  exact (anchor_top_iff base ht og).mpr ⟨_,_,_,_,_,_,a.top full.1⟩

theoremₛ universalLaw_models (h : M.Models ZFC) : M.SatisfiesSentence universalLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoUniversalLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht γ og
  exact universal_row_iff (Z := Z) ⟨h,hw,wk,reg⟩ ht og

theoremₛ universalLaw_derives : Derives ZFC universalLaw :=
  of_models (.zf .extensionality) fun _ => universalLaw_models

theoremₛ universalLaw_in_L_derives : Derives ZF (inL universalLaw) :=
  in_L _ fun _ h => universalLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
