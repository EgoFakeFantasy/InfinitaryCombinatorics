import CantorImage
import SlalomSize
import MadBlockImage

/-! A cover by closed null sets from the Laver property alone. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include Z C inj all

/-- Only finite words and their codes are pulled back. The real x can
be new and the set of paths through the old table can grow. -/
theoremₛ net_of_capture (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (old : Atlas_d pairs w Y) (family : Narrow.Tests_d pairs w X)
    (capt : Narrow.Captured_d (pairing C) (e w) (e X)) :
    Net_d (pairing C) (e w) (e Y) := by
  obtain_dep ⟨D,W,blocks,rect,stock⟩ := old
  have image := Mad.Blocks.image_space Z C e inj all hw nat blocks
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨R,hr,rfl⟩ := (all Y v).mp hv
    exact image_thin Z C e inj all nat image ((stock R).mp hr).2
  obtain_dep ⟨B,b,⟨E,code⟩⟩ := Mad.Blocks.space Z hw
  have eq := Z.1.eq_of_same_members B D (fun t => (b t).trans (blocks t).symm)
  subst B
  obtain_dep ⟨h,width,_⟩ := Narrow.successor_width Z hw
  obtain_dep ⟨f,ff,pay⟩ := allowances Z hw width.1.1
  obtain_dep ⟨a,pos,bound⟩ := alphabets Z hw blocks code ff
  obtain_dep ⟨V,sp⟩ := Narrow.space Z w a h
  have test := (family a V).mpr ⟨pos,h,width,sp⟩
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  intro x _
  obtain_dep ⟨g,fg,lt,write⟩ := prefix_codes C nat image (image_injection_l e inj all code)
    (image_function_l e inj all ff) (image_alphabet Z C e inj all bound) x
  obtain_dep ⟨t,ht,sub⟩ := capt _ _ ((edge _ _ _).mp test) g fg lt
  obtain ⟨s,hs,rfl⟩ := (all V t).mp ht
  obtain_dep ⟨R,rw,read⟩ := table Z hw blocks rect f E s
  have thin := thin_table Z hw blocks code ff pay width.1.1 pos.1 ((sp s).mp hs) read
  exact ⟨e R,(image_member_l e inj all).mpr ((stock R).mpr ⟨rw,thin⟩),
    image_path Z C e inj all nat image read write sub⟩
end

end CantorMass
end InfinitaryCombinatorics.CountableSupport
