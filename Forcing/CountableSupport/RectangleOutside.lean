import RectanglePull
import MatrixChain

/-! Outside coordinates through the common row and regular embeddings. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
include Z in
theoremₛ single_plan (sel : Pick_d M W i A T t) (missing : ¬Pick_d M S i A T t) :
    ∃ U, M.MemberSubset U W ∧ Split_d M S U ∧ Pick_d M U i A T t := by
  obtain_dep ⟨x,y,⟨v,key,hv⟩,xy,yt⟩ := sel
  obtainₛ U,one := ⟪{v,v}⟫
  have eq {z} (hz : M.mem z U) := ((one z).mp hz).elim id id
  refine ⟨U,fun z hz => (eq hz).symm ▸ hv,?_,x,y,⟨v,key,(one v).mpr (.inl rfl)⟩,xy,yt⟩
  rintro j P Q r pick ⟨a,d,⟨z,tag,hz⟩,ad,dr⟩
  rw [eq hz] at tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ad
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yt dr
  exact missing pick

theoremₛ at_slot (sys : Row_system_d pairs δ H K b) (on' : Loaded_d M δ b U H K)
    (hc : ent γ C H) (hj : ent γ J K) (ig : M.mem i γ)
    (sel : Pick_d M U i A T t) (ca : Check_d M b P A) (ct : Check_d M b Q T) :
    ∃ f, (∀ p x, ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x) ∧
      Reg_embed_d M P Q P C J C f := by
  have gd := (sys.conditions.2.2 γ).mpr ⟨C,hc⟩
  have og := sys.conditions.1.mem gd
  obtainₛ j,succ := ⟪succₛ(i)⟫
  have le : M.MemberSubset j γ := by
    intro x hx
    rcases (succ x).mp hx with hi | eq
    · exact og.transitive i ig x hi
    exact (Z.1.eq_of_same_members x i eq).symm ▸ ig
  have jd : M.mem j δ := by
    rcases Structure.IsOrdinal.trichotomy Z.1 (KP.successor_isOrdinal kp (og.mem ig) succ)
        og (KP.difference_exists_d kp) (KP.intersection_exists_d kp j γ) with eq | lt | gt
    · exact (Z.1.eq_of_same_members j γ eq).symm ▸ gd
    · exact sys.conditions.1.transitive γ gd j lt
    exact (KP.mem_irrefl_d kp γ (le _ gt)).elim
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hc ig
  obtain_dep ⟨E,he⟩ := (sys.conditions.2.2 j).mp jd
  obtain_dep ⟨I,hi⟩ := (sys.relations.2.2 j).mp jd
  obtain ⟨named,next⟩ := on' i j jd succ B R E I A T t hb hr he hi sel
  exact slot_later Z (sys.stages i B R hb hr) ca ct next (sys.stages j E I he hi).order named
    (sys.links j γ E I C J he hi hc hj le) (sys.stages γ C J hc hj).order

variable (hw : M.IsOmega w) (mat : Grid_d pairs w b δ X L)
    (lo : Cell_d M L S F G) (top : Cell_d M L W F' G')
    (sw : M.MemberSubset S W)
    (hb : ent γ B F) (hr : ent γ R G) (hd : ent γ D F') (hv : ent γ V G')
include hw mat lo top sw hb hr hd hv

/-- An outside coordinate in an executing subplan disjoint
from S. It need not be the only coordinate of that subplan. -/
theoremₛ outside (mid : Cell_d M L U H K) (on' : Loaded_d M δ b U H K)
    (uw : M.MemberSubset U W) (dis : Split_d M S U)
    (ig : M.mem i γ) (sel : Pick_d M U i A T t) (ca : Check_d M b P A) (ct : Check_d M b Q T) :
    ∃ C J f, order C J C ∧ Complete_d M C J D V ∧ Apart_d M B R C J D V ∧
      (∀ p x, ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x) ∧ Reg_embed_d M P Q P C J C f := by
  have tr := fork Z hw mat lo mid top sw uw dis
  have gd := (tr.upper.conditions.2.2 γ).mpr ⟨D,hd⟩
  obtain_dep ⟨C,hc⟩ := (tr.right.conditions.2.2 γ).mp gd
  obtain_dep ⟨J,hj⟩ := (tr.right.relations.2.2 γ).mp gd
  obtain_dep ⟨f,law,reg⟩ := at_slot Z tr.right on' hc hj ig sel ca ct
  exact ⟨C,J,f,(tr.right.stages γ C J hc hj).order,tr.other _ gd _ _ _ _ hc hj hd hv,
    apart Z hw tr gd _ _ _ _ _ _ hb hr hc hj hd hv,law,reg⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
