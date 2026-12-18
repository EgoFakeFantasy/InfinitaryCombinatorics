import CantorAlphabet

/-! Absoluteness of thinness and evaluation of a ground table at a new real. -/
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
include C inj all

/-- Fullness on finite words is stronger than preservation of membership
and follows from pulling back internally finite enumerations. -/
theoremₛ image_level (nat : N.IsOmega (e w))
    (blocks : Mad.Blocks.Space (pairing C) (e w) (e D))
    (hm : M.mem m w) (power : pow U m) : N.IsPowerSetOf (e U) (e m) := by
  intro y
  constructor
  · intro hy
    obtain ⟨t,ht,rfl⟩ := (all U y).mp hy
    exact (subset_iff e inj all).mpr ((power t).mp ht)
  intro sub
  have h := block_of_sub C nat blocks ((image_member_l e inj all).mpr hm) sub
  obtain ⟨t,_,rfl⟩ := (all D y).mp h
  exact (image_member_l e inj all).mpr ((power t).mpr ((subset_iff e inj all).mp sub))

include Z

theoremₛ image_thin (nat : N.IsOmega (e w))
    (blocks : Mad.Blocks.Space (pairing C) (e w) (e D))
    (thin : Thin_d pairs w R) : Thin_d (pairing C) (e w) (e R) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := (all w v).mp hv
  obtain_dep ⟨m,hm,B,U,A,d,u,⟨L,ba,⟨f,fn⟩⟩,rows⟩ := thin i hi
  refine ⟨e m,(image_member_l e inj all).mpr hm,e B,e U,e A,
    image_level C e inj all nat blocks hi d,image_level C e inj all nat blocks hm u,
    ⟨e L,image_product_l e inj all ba,e f,image_injection_l e inj all fn⟩,?_⟩
  intro y my
  obtain_dep ⟨j,t,jt,eq,rfl⟩ := image_entry_pull_l kp C.1 e inj all my
  exact (image_member_l e inj all).mpr (rows t (inj eq ▸ jt))

theoremₛ image_alphabet (bound : ∀ i b, ent i b a → Alphabet_d M f E i b) :
    ∀ i b, Entry_d N i b (e a) → Alphabet_d N (e f) (e E) i b := by
  intro v d vd
  obtain_dep ⟨i,b,ib,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all vd
  obtain_dep ⟨⟨z,hz⟩,cap⟩ := bound i b ib
  refine ⟨⟨e z,(image_member_l e inj all).mpr hz⟩,?_⟩
  intro u iu r ru y ry
  obtain_dep ⟨j,m,jm,ji,rfl⟩ := image_entry_pull_l kp C.1 e inj all iu
  obtain_dep ⟨t,x,tx,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all ry
  exact (image_member_l e inj all).mpr (cap m (inj ji ▸ jm) t ((subset_iff e inj all).mp ru) x tx)

theoremₛ image_path {x g : N.Domain} (nat : N.IsOmega (e w))
    (blocks : Mad.Blocks.Space (pairing C) (e w) (e D))
    (read : ∀ m t, ent m t R ↔ M.mem m w ∧ M.MemberSubset t m ∧
      ∀ i, ent i m f → ∀ b, ent t b E → ent i b s)
    (write : ∀ i m, Entry_d N i m (e f) → ∀ t, N.MemberSubset t m → Agree_d N m t x →
      ∀ y, Entry_d N t y (e E) → Entry_d N i y g)
    (sub : N.MemberSubset g (e s)) : Path_d N (e w) (e R) x := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  intro u hu
  obtain ⟨m,hm,rfl⟩ := (all w u).mp hu
  obtain_dep ⟨r,_,rm,_,_,p⟩ := decompose C (e m) x
  obtain ⟨t,_,rfl⟩ := (all D r).mp (block_of_sub C nat blocks hu rm)
  refine ⟨e t,rm,(edge m t R).mp ((read m t).mpr
    ⟨hm,(subset_iff e inj all).mp rm,?_⟩),patch_on p⟩
  intro i im b tb
  obtain_dep ⟨q,ib,hq⟩ := write _ _ ((edge i m f).mp im) _ rm (patch_on p) _ ((edge t b E).mp tb)
  exact (edge i b s).mpr ⟨q,ib,sub q hq⟩
end

end CantorMass
end InfinitaryCombinatorics.CountableSupport
