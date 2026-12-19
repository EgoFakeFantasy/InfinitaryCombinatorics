import MorassGeneratedLocations

/-! # Finite support on a limit of cuts

A finite part of the hull over the limit schedule is already in a
proper predecessor hull. The seed can be an entire ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

structure OpenCut (W r : M.Domain) : Prop where
  ne : ∃ e, M.mem e r
  higher : ∀ e, M.mem e r → ∃ f, M.mem f r ∧ Rd_entry_d e f W

theoremₛ cut_mono (h : Hull_d U B v κ p p X) (k : Hull_d U B r κ p p Y)
    (sub : M.MemberSubset v r) : M.MemberSubset X Y :=
  h.below k sub k.2.1.1 k.2.1.2.1 k.2.1.2.1

theoremₛ cut_capture (src : Basis Z ω U B W r) (op : OpenCut W r)
    (h : Hull_d U B r κ p p X) (fin : Finite_d (pairs Z) ω q)
    (sub : M.MemberSubset q X) :
    ∃ v Y, Earlier_d W r v ∧ Hull_d U B v κ p p Y ∧ M.MemberSubset q Y := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ D, read := ⟪Y ∈ P | ∃ v, Earlier_d(W,r,v) ∧ Hull_d(U,B,v,κ,p,p,Y)⟫
  have get e (er : M.mem e r) : ∃ Y, M.mem Y D ∧ ∃ v, Pred_d W r e v ∧
      Hull_d U B v κ p p Y := by
    obtain ⟨v,pr⟩ := pred_ex Z W r e
    have old := pr.earlier src.ord er
    obtain ⟨Y,k⟩ := (src.cut old.1.1).hull (sub_comp h.2.1.1 h.1)
      (sub_comp h.2.1.2.1 h.1) (sub_comp h.2.1.2.1 h.1)
    exact ⟨Y,(read Y).mpr ⟨(pow Y).mpr k.1,v,old,k⟩,v,pr,k⟩
  obtain ⟨d,dr⟩ := op.ne
  obtain ⟨V,vd,_,_,cv⟩ := get d dr
  have dir : Directed_d D := by
    refine ⟨⟨V,vd⟩,?_⟩
    intro Y yd T td
    obtain ⟨_,v,ev,f⟩ := (read Y).mp yd
    obtain ⟨_,t,et,g⟩ := (read T).mp td
    rcases ev.1.compare src.ord et.1 with l|l
    · exact ⟨T,td,cut_mono f g l,sub_id _⟩
    exact ⟨Y,yd,sub_id _,cut_mono g f l⟩
  have base Y (m : M.mem Y D) : Shut_d B Y := by
    obtain ⟨_,_,_,k⟩ := (read Y).mp m
    exact k.2.1.2.2.2.1
  have step : Enforced D r := by
    intro e er Y yd
    obtain ⟨f,fr,ef⟩ := op.higher _ er
    obtain ⟨T,td,t,g,k⟩ := get _ fr
    have et := (g e).mpr ⟨er,ef⟩
    obtain ⟨_,v,ev,l⟩ := (read Y).mp yd
    rcases ev.1.compare src.ord (g.earlier src.ord fr).1 with a|a
    · exact ⟨T,td,cut_mono l k a,k.2.1.2.2.2.2 _ et⟩
    exact ⟨Y,yd,sub_id _,l.2.1.2.2.2.2 _ (a _ et)⟩
  have cp : Covered_d D p := fun x m => ⟨V,vd,cv.2.1.2.1 _ m⟩
  obtain ⟨Y,yd,qy⟩ := h.capture Z src.hw src.base src.top dir
    (fun x m => ⟨V,vd,cv.2.1.1 _ m⟩) cp cp base step fin sub
  obtain ⟨_,v,ev,k⟩ := (read _).mp yd
  exact ⟨v,Y,ev,k,qy⟩

end InfinitaryCombinatorics.Jensen.Morass
