import SlalomAvoid
import SlalomSize
import SlalomImage

/-! Pointwise separation by old reals from the Laver property. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Separate_d / separate_m (w Y) in M using I :=
  ⟪(∀ g ∈ Y, Formula.satisfies_isFunctionFromTo_iff(g,w,w)) ∧
    ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → ∃ g ∈ Y,
      ∀ i x, entry_sat_l(i,x,f) → ¬ entry_sat_l(i,x,g)⟫

/-- Every new real has an old real differing everywhere. Apply the
Laver property to its projection onto an old alphabet strictly larger
than the width. Choose a missing letter inside this alphabet back in
the ground. -/
theoremₛ separate {N : Structure.{u}} (hw : M.IsOmega w) (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : N.IsOmega (e w)) (old : M.IsFunctionSpace pairs Y w w)
    (family : Tests_d pairs w X) (capt : Captured_d (pairing C) (e w) (e X)) :
    Separate_d (pairing C) (e w) (e Y) := by
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := (all Y t).mp ht
    exact image_function_l e inj all ((old g).mp hg)
  intro f ff
  obtain_dep ⟨h,width,_⟩ := successor_width Z hw
  obtain_dep ⟨a,ha,lt⟩ := (Bounding.full Z hw old).2 h width.1.1
  have fa := (old a).mp ha
  have pos : Positive_d pairs w a := by
    refine ⟨fa,?_⟩
    intro i m im
    obtain_dep ⟨k,_,ik⟩ := width.1.1.2.2 i (fa.input_mem_of_pairMember im)
    exact ⟨k,lt i k m ik im⟩
  obtain_dep ⟨W,sp⟩ := space Z w a h
  obtain_dep ⟨p,fp,pa,fix⟩ := project C nat (image_positive Z C e inj all pos) ff
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  have ent := (family a W).mpr ⟨pos,h,width,sp⟩
  obtain_dep ⟨t,ht,sub⟩ := capt _ _ ((edge a W X).mp ent) p fp pa
  obtain ⟨s,hs,rfl⟩ := (all W t).mp ht
  obtain_dep ⟨g,fg,ga,out⟩ := outside Z hw width fa lt ((sp s).mp hs)
  refine ⟨e g,(image_member_l e inj all).mpr ((old g).mpr fg),?_⟩
  intro i x ix hit
  obtain_dep ⟨j,y,jy,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all hit
  obtain_dep ⟨m,_,jm⟩ := fa.2.2 j (fg.input_mem_of_pairMember jy)
  obtain_dep ⟨b,by',hb⟩ := fix _ _ _ ix ((edge j m a).mp jm)
    ((image_member_l e inj all).mpr (ga j y m jy jm))
  exact out j y jy ((edge j y s).mpr ⟨b,by',sub b hb⟩)

end Narrow

end InfinitaryCombinatorics.CountableSupport
