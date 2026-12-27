import InfinitaryCombinatorics.Constructible.MorassTwoLateLaw
import MorassTwoClockLaw

/-! # Object proof of simultaneous realization along the levels

First fix the tower. Then quantify over the terminal plans of
the indicated length, keeping the forcing-free ZFC derivation
and its relativization to L separate.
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

theoremₛ clock_tower_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (og : M.IsOrdinal γ) :
    M.mem γ θ ↔ ∃ F V ξ g q d, ClockTower_d (pairs Z) κ θ γ F V ξ g q d := by
  rw [late_top_iff base ht og]
  constructor
  · rintro ⟨_,_,_,_,_,_,h⟩
    exact ⟨_,_,_,_,_,_,h,h.family base ht.1 og⟩
  rintro ⟨_,_,_,_,_,_,h⟩
  exact ⟨_,_,_,_,_,_,h.1⟩

theoremₛ clockLaw_models (h : M.Models ZFC) : M.SatisfiesSentence clockLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoClockLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht γ og
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨fun _ _ _ _ _ _ top => top.family base ht.1 og,clock_tower_iff base ht og⟩

theoremₛ clockLaw_derives : Derives ZFC clockLaw :=
  of_models (.zf .extensionality) fun _ => clockLaw_models

theoremₛ clockLaw_in_L_derives : Derives ZF (inL clockLaw) :=
  in_L _ fun _ h => clockLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
