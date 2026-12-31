import CenteredTest
import SlalomSize
import MadBlockImage
import CantorImage

/-! Predicting prefixes in σ-centered extensions and transferring them to later stages. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open CantorMass

include Z in
theoremₛ image_hit {N : Structure.{u}} (C₀ : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (all : ∀ a y, N.mem y (j a) ↔ ∃ t, M.mem t a ∧ j t = y)
    (hit : PrefixHit_d M w E g x) : PrefixHit_d N (j w) (j E) (j g) (j x) := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj all
  have edge := image_entry_iff_l j inj all (KP.exists_pair kp) C₀.1
  intro v hv
  obtain ⟨n,hn,rfl⟩ := (all w v).mp hv
  obtain_dep ⟨i,hi,ni,m,t,a,s,ta,ia,tx⟩ := hit n hn
  refine ⟨j i,mem.mpr hi,mem.mpr ni,j m,j t,j a,
    (image_successor_iff_l kp C₀.1 j inj all).mp s,(edge _ _ _).mp ta,(edge _ _ _).mp ia,?_⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := (all m y).mp hy
  exact mem.trans ((tx u hu).trans mem.symm)

variable {Ω : M.Domain → Prop}
local_alias "ext" => extension_l M zf D V D Ω

/-- Use the same ground injection for all names, including when the
ambient universe has nonstandard finite words. -/
theoremₛ predict (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (cover : Sigma_d pairs w D V) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (ez : (ext).Models ZFC) (e : M.Domain → (ext).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ t, M.mem t a ∧ e t = y) (inj : Function.Injective e)
    (nat : (ext).IsOmega (e w))
    (blocks : Mad.Blocks.Space pairs w B) (names : M.IsSetInjectionFromTo pairs E B w)
    (x : (ext).Domain) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ PrefixHit_d (ext) (e w) (e E) (e g) x := by
  obtain_dep ⟨f,width,step⟩ := Narrow.successor_width Z hw
  obtain_dep ⟨a,pos,bound⟩ := alphabets Z hw blocks names width.1.1
  have finiteWords := Mad.Blocks.image_space Z ez e inj all hw nat blocks
  have code : (ext).IsSetInjectionFromTo (pairing ez) (e E) (e B) (e w) :=
    image_injection_l e inj all names
  have ff : (ext).IsSetFunctionFromTo (pairing ez) (e f) (e w) (e w) :=
    image_function_l e inj all width.1.1
  obtain_dep ⟨h,fh,ha,enc⟩ := prefix_codes ez nat finiteWords code ff
    (image_alphabet Z ez e inj all bound) x
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) h
  obtain_dep ⟨g,fg,_,win⟩ := name_guess Z hw O cover pos b t
  have hit := win Ω gen gb ez e chk all inj h val fh ha
  refine ⟨g,fg,?_⟩
  intro n hn
  obtain_dep ⟨i,hi,ni,y,_,iy,iy'⟩ := hit n hn
  obtain_dep ⟨m,hm,im⟩ := ff.2.2 i hi
  obtain_dep ⟨j,l,jl,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj all im
  obtain_dep ⟨r,_,rm,_,_,p⟩ := decompose ez (e l) x
  obtain_dep ⟨u,_,ru⟩ := code.1.2.2 r (block_of_sub ez nat finiteWords hm rm)
  have iu := enc _ _ im r rm (patch_on p) u ru
  have eq := fh.1.2 _ y u iy' iu
  subst y
  exact ⟨e j,hi,ni,e l,r,u,(image_successor_iff_l kp ez.1 e inj all).mp (step j l jl),ru,iy,patch_on p⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
