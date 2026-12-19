import CondenseCover

/-! # Compatibility of the local collapses

Restrict the Mostowski map to a marked level. The image is exactly
the value of its marker. Uniqueness of the transitive collapse then
identifies both this image and the restricted graph. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ restrict_iso (Z : M.Models ZF) (iso : Mc_iso_d X T j)
    (tr : M.TransitiveSet T) (k : Rd_entry_d V W j) (cut : Slice_d X V Y) :
    ∃ F, Mc_map_d Y W F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x Y ∧ Rd_entry_d x y j := by
  let I := pairs Z
  obtainₛ F, fn, r := ⟪x ∈ Y ↦ y ∈ W | rd_entry0_sat_l(x,y,j)⟫ using I
  case total =>
    intro x m
    obtain ⟨y,_,g⟩ := iso.function.2.1 x (cut.left x m)
    exact ⟨y,g⟩
  case unique => exact fun _ _ _ _ => Transitions.value_unique iso.function
  case bound => exact fun _ _ m g => (iso.member _ _ _ _ g k).mp (cut.right _ m)
  refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,r⟩
  · intro y m
    obtain ⟨x,xv,e⟩ := Transitions.pull iso tr k m
    exact ⟨x,(r x y).mpr ⟨(cut x).mpr ⟨(iso.function.bound_l e).1,xv⟩,e⟩⟩
  exact fun _ _ _ _ e f => iso.member _ _ _ _ ((r _ _).mp e).2 ((r _ _).mp f).2

structure LimitMap (Z : M.Models ZF) (ω γ U L X T j : M.Domain) : Prop
    extends AtLimit Z ω γ U L X where
  tr : M.TransitiveSet T
  iso : Mc_iso_d X T j

namespace LimitMap
variable (h : LimitMap Z ω γ U L X T j)
include h

theoremₛ src (e : Rd_entry_d x x' j) : M.mem x X := (h.iso.function.bound_l e).1

theoremₛ tar (e : Rd_entry_d x x' j) : M.mem x' T := (h.iso.function.bound_l e).2

theoremₛ map (xx : M.mem x X) : ∃ x', Rd_entry_d x x' j := by
  obtain ⟨x',_,e⟩ := h.iso.function.2.1 _ xx
  exact ⟨x',e⟩

theoremₛ part (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N)
    (k : Rd_entry_d V W j) (cut : Slice_d X V Y) :
    ∃ η R F, M.MemberSubset η δ ∧ Layer_d (pairs Z) ω η W R ∧
      Collapse_d (pairs Z) ω V N Y W R F ∧
      ∀ x y, Rd_entry_d x y F ↔ M.mem x Y ∧ Rd_entry_d x y j := by
  obtain ⟨η,B,R,F,b,r,c⟩ := h.local_map d v cut
  obtain ⟨G,g,t⟩ := restrict_iso Z h.iso h.tr k cut
  have tw := Transitions.transitive_image h.iso h.tr k (v.tr h.hw)
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z) c.1.toMc_map_d g (r.tr h.hw) tw
  exact ⟨η,R,F,b,r,c,t⟩

theoremₛ image (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N)
    (k : Rd_entry_d V W j) :
    ∃ η R, M.mem η γ ∧ Layer_d (pairs Z) ω η W R := by
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  obtain ⟨η,R,_,b,r,_⟩ := h.part d v k cut
  exact ⟨η,R,sub_lt Z r.ord b d h.layer.ord,r⟩

theoremₛ earlier (xt : M.mem x T) :
    ∃ η W R, M.mem η γ ∧ Layer_d (pairs Z) ω η W R ∧ M.mem W T ∧ M.mem x W := by
  obtain ⟨y,e⟩ := h.iso.onto x xt
  have m := h.sub _ (h.src e)
  obtain ⟨_,V,_,d,v,vx,yv,_⟩ := h.two m m
  obtain ⟨W,k⟩ := h.map vx
  obtain ⟨η,R,b,r⟩ := h.image d v k
  exact ⟨η,W,R,b,r,h.tar k,(h.iso.member _ _ _ _ e k).mp yv⟩

end LimitMap

end InfinitaryCombinatorics.Jensen.Fine
