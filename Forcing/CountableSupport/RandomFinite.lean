import RandomResponse
import MadBlockImage

/-! Finite word sets and their counting bounds along member-full maps. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass
variable {w A B D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include C inj all

theoremₛ finite_power (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (fa : fin A)
    (u : pow U A) : N.IsPowerSetOf (e U) (e A) := by
  obtain_dep ⟨n,hn,f,hf⟩ := fa
  have size : Finite_d (pairing C) (e w) (e A) :=
    ⟨e n,(image_member_l e inj all).mpr hn,e f,image_injection_l e inj all hf⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (all U y).mp hy
    exact (subset_iff e inj all).mpr ((u x).mp hx)
  intro sub
  obtain_dep ⟨x,hx,_,rfl⟩ := Mad.Blocks.finite_pull Z C e inj all hw nat sub
    (ZF.finite_subset_l (pairing C) (ZFC.models_zf_l C) size sub)
  exact (image_member_l e inj all).mpr ((u x).mpr hx)

/-- Only the source has to be finite. Pull back the composite of
a bijection from a natural number with the proposed injection. -/
theoremₛ finite_le (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (fa : fin A) :
    N.CardinalLessOrEqual (pairing C) (e A) (e B) ↔ card A B := by
  refine ⟨?_,fun ⟨f,hf⟩ => ⟨e f,image_injection_l e inj all hf⟩⟩
  rintro ⟨g,hg⟩
  obtain_dep ⟨n,hn,an⟩ := fa
  obtain_dep ⟨m,f,hm,_,bij⟩ := ZF.small_enumeration_l pairs zf
    (ZF.omega_cardinal_l pairs zf hw) hn an
  have z := ZFC.models_zf_l C
  obtain_dep ⟨h,hh⟩ := ZF.exists_compositionInjection z (pairing C)
    (image_injection_l e inj all bij.1) hg
  obtain_dep ⟨k,d,_,fd,eq,rfl⟩ := image_finite_function_pull_l zf z e inj all hw nat
    ((image_member_l e inj all).mpr hm) hh.1
  have same := inj eq
  subst k
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  have mb : card m B := ⟨d,fd,fun x y t xt yt => inj
    (hh.2 _ _ _ ((edge x t d).mp xt) ((edge y t d).mp yt))⟩
  obtain_dep ⟨j,fj⟩ := (show M.Equinumerous pairs m A from ⟨f,bij⟩).symm zf pairs
  exact trans Z ⟨j,fj.1⟩ mb

theoremₛ image_upper (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (fd : fin D) (fa : fin A) :
    Upper_d (pairing C) (e D) (e A) (e B) ↔ Upper_d pairs D A B := by
  obtainₛ T,rect := ⟪D × A⟫ using pairs
  have rt : N.IsCartesianProduct (pairing C) (e T) (e D) (e A) := image_product_l e inj all rect
  constructor
  · rintro ⟨U,u,h⟩
    have eq := C.1.eq_of_same_members U (e T) fun x => (u x).trans (rt x).symm
    subst U
    exact ⟨T,rect,(finite_le Z C e inj all hw nat (ZF.finite_product_l pairs zf hw fd fa rect)).mp h⟩
  rintro ⟨U,u,f,h⟩
  exact ⟨e U,image_product_l e inj all u,e f,image_injection_l e inj all h⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
