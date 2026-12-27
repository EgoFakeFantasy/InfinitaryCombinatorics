import InfinitaryCombinatorics.Constructible.MorassTwoRoomyEntrance

/-! # A common branch for all charts of bounded length

Both the tower and the selected function precede the
quantification over incoming arrows. At the old endpoint
the corresponding pivot lands just before the final split.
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

theoremₛ Tower_d.common_branch (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (root : Rooted_d U H) (ia : Le_d i a) (ci : Cell_d D i u A)
    (ak : M.mem α κ) (sub : M.MemberSubset X u) :
    ∃ F K W R k l b c w m n, CommonBranch_d (pairs Z) κ D U h a i u α X F K W R k l b c w m n := by
  obtain ⟨E,B,T,L,k,b,w,m,hk,mid,p,room⟩ := src.roomy_entrance base root ia ci ak sub
  obtain ⟨F,K,W,R,c,n,h⟩ := src.install_room base ia ci hk mid p room
  exact ⟨F,K,W,R,k,L,b,c,w,m,n,h⟩

theoremₛ roomLaw_models (h : M.Models ZFC) : M.SatisfiesSentence roomLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRoomLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ _ _ _ _ _ _ _ _ _ _ _ hw wk reg src root ia ci ak sub
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := src.common_branch base root ia ci ak sub
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,p,?_,p.2.2.1.extend_all base⟩
  rintro rfl
  exact p.arrows base src ia ci

theoremₛ roomLaw_derives : Derives ZFC roomLaw :=
  of_models (.zf .extensionality) fun _ => roomLaw_models

theoremₛ roomLaw_in_L_derives : Derives ZF (inL roomLaw) :=
  in_L _ fun _ h => roomLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
