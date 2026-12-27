import InfinitaryCombinatorics.Constructible.MorassTwoCutExtension

/-! # Arbitrary internal gap sets on a right branch

The tower is rooted. The prescribed set of labels is internal, with
no finiteness hypothesis. After installing the entrance every further
request table can be followed on the remaining proper stages.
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

theoremₛ Tower_d.all_entrances (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (root : Rooted_d U H) (ia : M.mem i a) (lab : EntranceLabels_d D i X) :
    ∃ F K W R k l b c t n, CutWitness_d (pairs Z) κ D U j a i X F K W R k l b c t n := by
  obtain ⟨_,_,_,_,_,_,_,jk,mid,keep,leg,gaps⟩ := src.arbitrary_cut_set base root ia lab
  obtain ⟨_,_,_,_,_,_,_,w⟩ := src.install_cuts base ia jk mid keep leg gaps
  exact ⟨_,_,_,_,_,_,_,_,_,_,w⟩

theoremₛ allEntrances_models (h : M.Models ZFC) : M.SatisfiesSentence allEntrances := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAllEntrancesLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ _ _ _ _ _ _ hw wk reg src root
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨fun _ _ _ => src.finish_track base root,?_⟩
  intro i X ia lab
  obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩ := src.all_entrances base root ia lab
  exact ⟨_,_,_,_,_,_,_,_,_,_,w,w.2.2.1.extend_all base⟩

theoremₛ allEntrances_derives : Derives ZFC allEntrances :=
  of_models (.zf .extensionality) fun _ => allEntrances_models

theoremₛ allEntrances_in_L_derives : Derives ZF (inL allEntrances) :=
  in_L _ fun _ h => allEntrances_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
