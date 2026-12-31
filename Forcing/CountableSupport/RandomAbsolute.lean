import RandomLetters
import RandomFinite

/-! Absoluteness of finite codes, the dyadic price and membership at checked points. -/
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

/-- Convert a pricing witness to the actual finite sets chosen for
the computation. -/
theoremₛ price (sj : M.SuccessorOf j i) (d : pow D j) (u : pow U n) :
    Price_d pairs i n A ↔ Upper_d pairs D A U := by
  refine ⟨?_,fun h => ⟨j,D,U,sj,d,u,h⟩⟩
  rintro ⟨l,B,V,s,b,v,h⟩
  have eq := s.eq Z.1 sj
  subst l
  have db := Z.1.eq_of_same_members D B fun x => (d x).trans (b x).symm
  have uv := Z.1.eq_of_same_members U V fun x => (u x).trans (v x).symm
  subst B V
  exact h

variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include C inj all

include Z

theoremₛ image_space (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (space : Space_d M w K) :
    Space_d N (e w) (e K) := by
  intro t
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := (all K t).mp ht
    obtain_dep ⟨n,hn,A,tag,valid⟩ := (space s).mp hs
    refine ⟨e n,(image_member_l e inj all).mpr hn,e A,image_kpair_l e all tag,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (all A y).mp hy
    exact (subset_iff e inj all).mpr (valid x hx)
  rintro ⟨m,hm,B,tag,valid⟩
  obtain ⟨n,hn,rfl⟩ := (all w m).mp hm
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtainₛ V,v := ⟪𝒫(U)⟫
  have nu := finite_power Z C e inj all hw nat ⟨n,hn,refl Z n⟩ u
  have nv := finite_power Z C e inj all hw nat (small_words Z hw hn u) v
  have bv := (nv B).mpr fun y hy => (nu y).mpr (valid y hy)
  obtain ⟨A,ha,rfl⟩ := (all V B).mp bv
  obtain_dep ⟨s,code⟩ := pairs.total n A
  exact (all K t).mpr ⟨s,(space s).mpr ⟨n,hn,A,code,
    fun a h => (u a).mp ((v A).mp ha a h)⟩,(pairing C).unique (image_kpair_l e all code) tag⟩

theoremₛ image_alphabet (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (a : Alphabet_d pairs w E) :
    Alphabet_d (pairing C) (e w) (e E) := by
  obtain_dep ⟨K,keys,f⟩ := a
  exact ⟨e K,image_space Z C e inj all hw nat keys,image_injection_l e inj all f⟩

theoremₛ price_iff (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (hi : M.mem i w)
    (hn : M.mem n w) (valid : ∀ a, M.mem a A → M.MemberSubset a n) :
    Price_d (pairing C) (e i) (e n) (e A) ↔ Price_d pairs i n A := by
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  obtainₛ D,d := ⟪𝒫(j)⟫
  obtainₛ U,u := ⟪𝒫(n)⟫
  have nt : N.SuccessorOf (e j) (e i) := image_successor_l (hEN := C.1) e inj all Z.1 s
  have nd := finite_power Z C e inj all hw nat ⟨j,hj,refl Z j⟩ d
  have nu := finite_power Z C e inj all hw nat ⟨n,hn,refl Z n⟩ u
  have fa := ZF.finite_subset_l pairs zf (small_words Z hw hn u)
    (fun a ha => (u a).mpr (valid a ha))
  exact (price C nt nd nu).trans ((image_upper Z C e inj all hw nat
    (small_words Z hw hj d) fa).trans (price Z s d u).symm)

omit C Z in
theorem pattern_iff : Pattern_d N (e n) (e A) (e x) ↔ Pattern_d M n A x := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  constructor
  · rintro ⟨y,h,ok⟩
    obtain ⟨a,ha,rfl⟩ := (all A y).mp h
    exact ⟨a,ha,fun i hi => mem.symm.trans ((ok (e i) (mem.mpr hi)).trans mem)⟩
  rintro ⟨a,ha,ok⟩
  refine ⟨e a,mem.mpr ha,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (all n y).mp hy
  exact mem.trans ((ok i hi).trans mem.symm)

/-- Old and new reals are allowed to have different ambient Cantor
spaces. A checked real reads the same bit of a checked code. -/
theoremₛ lit_iff (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (alpha : Alphabet_d pairs w E)
    (hi : M.mem i w) : Lit_d (pairing C) (e E) (e i) (e v) (e x) ↔ Lit_d pairs E i v x := by
  obtain_dep ⟨K,keys,f⟩ := alpha
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  constructor
  · rintro ⟨m,B,⟨s,sv,sb,cost⟩,hit⟩
    obtain_dep ⟨t,y,ty,rfl,eq⟩ := image_entry_pull_l kp C.1 e inj all sv
    have eq' := inj eq
    subst y
    obtain_dep ⟨n,hn,A,tag,valid⟩ := (keys t).mp (f.1.input_mem_of_pairMember ty)
    obtain ⟨rfl,rfl⟩ := (pairing C).injective (image_kpair_l e all tag) sb
    exact ⟨n,A,⟨t,ty,tag,(price_iff Z C e inj all hw nat hi hn valid).mp cost⟩,
      (pattern_iff e inj all).mp hit⟩
  rintro ⟨n,A,⟨t,tv,ta,cost⟩,hit⟩
  obtain_dep ⟨m,hm,B,tb,valid⟩ := (keys t).mp (f.1.input_mem_of_pairMember tv)
  obtain ⟨rfl,rfl⟩ := pairs.injective ta tb
  exact ⟨e n,e A,⟨e t,(edge _ _ _).mp tv,image_kpair_l e all ta,
    (price_iff Z C e inj all hw nat hi hm valid).mpr cost⟩,(pattern_iff e inj all).mpr hit⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
