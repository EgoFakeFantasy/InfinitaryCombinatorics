import InfinitaryCombinatorics.Constructible.MorassTwoChange
import MorassTwoTwinLaw

/-! # Moving two coordinates together in a morass tower

A pair of arbitrary order comparisons is realized on the same upper leg.
The first move acts on the second row before its own comparison is installed.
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

theoremₛ Tower_d.twin (src : Tower_d (pairs Z) κ D N U H i a)
    (base : Base Z ω κ) (root : Rooted_d U H) (xz : M.mem x z) (za : M.mem z a)
    (os : M.IsOrdinal σ) (ot : M.IsOrdinal τ) (bk : M.mem β κ) (gk : M.mem γ κ)
    (mf : RowMark_d D x σ f) (mp : RowMark_d D z τ p)
    (as' : Arrow_d σ β s) (at' : Arrow_d τ γ t) :
    ∃ F W k y w g q, TwinBridge_d (pairs Z) κ D U i a x z f p β γ s t F W k y w g q := by
  have xa := (base.ord.mem src.1).transitive _ za _ xz
  obtain ⟨E,V,j,y,g,one⟩ := src.change base root xa os bk mf as'
  obtain ⟨r,h,carry,mh⟩ := one.carry base.ord src xz za mp
  obtain ⟨_,_,cj,rb⟩ := carry.2.2.1
  obtain ⟨_,_,mid,_⟩ := one.2.2.1.top cj
  have root' := one.2.2.2.1.1.rooted root Z src.2.2.2.2.1
    src.2.2.2.2.2.1.predecessor_mem mid.2.2.2.2.1
  obtain ⟨F,W,k,w,q,two⟩ := mid.change base root' rb ot gk mh at'
  exact ⟨F,W,k,y,w,g,q,one.twin base.ord src xz za mp mid carry mh two⟩

theoremₛ twinLaw_models (h : M.Models ZFC) : M.SatisfiesSentence twinLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTwinLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H i a x z σ τ β γ b p s t hw wk reg src
  exact src.twin (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ twinLaw_derives : Derives ZFC twinLaw :=
  of_models (.zf .extensionality) fun _ => twinLaw_models

theoremₛ twinLaw_in_L_derives : Derives ZF (inL twinLaw) :=
  in_L _ fun _ h => twinLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
