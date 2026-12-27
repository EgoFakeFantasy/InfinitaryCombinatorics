import InfinitaryCombinatorics.Constructible.MorassTwoCommonFactor
import InfinitaryCombinatorics.Constructible.MorassTwoProjectedShift
import MorassTwoChangeLaw

/-! # A prescribed abstract comparison on an actual tower

After a bottom move, use the image of the abstract gap set to
choose one entrance. Extra space above the last mark provides
the bound needed for the next limit.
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

theoremₛ Tower_d.change_last (src : Tower_d (pairs Z) κ D N U H i a)
    (base : Base Z ω κ) (root : Rooted_d U H) (xa : M.mem x a)
    (os : M.IsOrdinal σ) (bk : M.mem β κ)
    (mark : RowMark_d D x σ f) (at' : Arrow_d σ β t) :
    ∃ F W l y g, ChangeBridge_d (pairs Z) κ D U i a x f β t F W l y g ∧
      ∃ m, LastPivot_d F W i l x y m := by
  obtain ⟨E,B,V,L,b,mid,keep,ab,reset⟩ := src.reset_next base
  have oh := src.2.2.2.2.1
  have root' := keep.1.rooted root Z oh src.2.2.2.2.2.1.predecessor_mem mid.2.2.2.2.1
  have xn := (src.upper base.ord).low.down src.2.1.predecessor_mem xa
  obtain ⟨u,A,c,af⟩ := mark.copy (keep.copies src).1 xn
  obtain ⟨X,sub,cuts⟩ := cut_image Z af t
  obtain ⟨α,ak,ba⟩ := base.lim.2.2 _ bk
  have xb := (base.ord.mem mid.1).transitive _ ab _ xa
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,branch⟩ := mid.common_branch base root' (.inr xb) c ak sub
  obtain ⟨_,p,q⟩ := branch.change_last base src mid keep reset xa os (base.ord.mem bk) ba
    (base.ord.mem ak) af at' cuts
  exact ⟨_,_,_,_,_,p,_,q⟩

theoremₛ Tower_d.change (src : Tower_d (pairs Z) κ D N U H i a)
    (base : Base Z ω κ) (root : Rooted_d U H) (xa : M.mem x a)
    (os : M.IsOrdinal σ) (bk : M.mem β κ)
    (mark : RowMark_d D x σ f) (at' : Arrow_d σ β t) :
    ∃ F W l y g, ChangeBridge_d (pairs Z) κ D U i a x f β t F W l y g := by
  obtain ⟨_,_,_,_,_,p,_⟩ := src.change_last base root xa os bk mark at'
  exact ⟨_,_,_,_,_,p⟩

theoremₛ changeLaw_models (h : M.Models ZFC) : M.SatisfiesSentence changeLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoChangeLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U H i a x σ β f t hw wk reg src
  exact src.change (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ changeLaw_derives : Derives ZFC changeLaw :=
  of_models (.zf .extensionality) fun _ => changeLaw_models

theoremₛ changeLaw_in_L_derives : Derives ZF (inL changeLaw) :=
  in_L _ fun _ h => changeLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
