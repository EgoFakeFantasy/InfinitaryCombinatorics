import InfinitaryCombinatorics.Constructible.MorassTwoInterpolate

/-! # Installing the interpolated arrow

Keep the interpolating order embedding when the right branch
is installed. The same tower then admits arbitrary further
requests at proper stages.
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

theoremₛ Tower_d.interpolated_entrance (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (root : Rooted_d U H) (ia : M.mem i a) (ci : Cell_d D i u A)
    (ak : M.mem α κ) (data : Arrow_d u α t) :
    ∃ F K W R k l b c m n g X, CutWitness_d (pairs Z) κ D U h a i X F K W R k l b c m n ∧
      ExactCuts_d X t ∧ Interpolates_d F i b α t m g := by
  obtain ⟨_,_,_,_,_,_,_,_,hk,mid,p,it⟩ := src.interpolate base root ia ci ak data
  obtain ⟨_,gaps⟩ := represented_cuts Z data
  obtain ⟨_,_,_,_,_,_,_,w,e⟩ := src.install_interpolation base ia hk mid p it gaps
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,gaps,e⟩

theoremₛ interpolationLaw_models (h : M.Models ZFC) : M.SatisfiesSentence interpolationLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoInterpolationLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ _ _ _ _ _ _ _ _ _ _ _ hw wk reg src root ia ci ak data
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨src.interpolate base root ia ci ak data,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,gaps,e⟩ := src.interpolated_entrance base root ia ci ak data
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,gaps,e,w.2.2.1.extend_all base⟩

theoremₛ interpolationLaw_derives : Derives ZFC interpolationLaw :=
  of_models (.zf .extensionality) fun _ => interpolationLaw_models

theoremₛ interpolationLaw_in_L_derives : Derives ZF (inL interpolationLaw) :=
  in_L _ fun _ h => interpolationLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
