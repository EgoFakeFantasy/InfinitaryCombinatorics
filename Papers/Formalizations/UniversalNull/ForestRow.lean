import Formalizations.UniversalNull.ForestSlots

/-! Fill a forest using a label assignment, with the top label
outside the specified keys. The order at a fixed level is pointwise. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (pn : M.IsPowerSetOf U n) (slots : M.IsCartesianProduct pairs I n U)
    (sys : System_d pairs w P X T R b D V)
include hw py hn pn slots sys

theoremₛ install (hb : M.mem b T) (fn : M.IsSetFunctionFromTo pairs f I T) :
    ∃ p, M.mem p D ∧ Level_d M w P b p n ∧ Records_d M I p f := by
  obtainₛ p,fp,read := ⟪u ∈ X ↦ a ∈ T | ∃ k x, kpair_sat_l(u,k,x) ∧ uses_sat_l(n,b,f,k,x,a)⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨k,_,x,_,key⟩ := (sys.1 u).mp hu
    by_cases h : M.mem k n
    · obtain_dep ⟨i,hi,slot⟩ := slot_exists Z pn slots h x
      obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
      exact ⟨a,k,x,key,.inl ⟨h,i,slot,ia⟩⟩
    exact ⟨b,k,x,key,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro u _ a c ⟨k,x,key,first⟩ ⟨l,y,key',second⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    rcases first with ⟨h,i,si,ia⟩ | ⟨h,rfl⟩ <;> rcases second with ⟨g,j,sj,jc⟩ | ⟨g,rfl⟩
    · exact fn.1.2 i a c ia ((slot_unique Z sj si) ▸ jc)
    · exact (g h).elim
    · exact (h g).elim
    rfl
  case bound =>
    rintro _ _ _ ⟨_,_,_,(⟨_,_,_,ia⟩|⟨_,rfl⟩)⟩
    · exact fn.output_mem_of_pairMember ia
    exact hb
  have put k (hk : M.mem k w) x (hx : M.mem x P) a (use' : Uses_d M n b f k x a) :
      Label_d M p k x a := by
    obtain_dep ⟨u,key⟩ := (pairs).total k x
    exact ⟨u,key,(read u a).mpr ⟨(sys.1 u).mpr ⟨k,hk,x,hx,key⟩,k,x,key,use'⟩⟩
  have level : Level_d M w P b p n := by
    refine ⟨fun k hk out x hx => put k hk x hx b (.inr ⟨out,rfl⟩),?_⟩
    rintro k hk x _ y hy xy a ⟨u,key,ua⟩
    obtain_dep ⟨_,l,v,key',spec⟩ := (read u a).mp ua
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key' key
    apply put _ hk _ hy
    rcases spec with ⟨h,i,⟨d,kd,dn,xd⟩,ia⟩ | h
    · exact .inl ⟨h,i,⟨d,kd,dn,fun j hj => (xy j hj).symm.trans (xd j hj)⟩,ia⟩
    exact .inr h
  refine ⟨p,(sys.2.1 p).mpr ⟨fp,n,hn,level⟩,level,?_⟩
  intro i hi k y key a ia
  obtain ⟨kn,hk,yn,hy⟩ := slot_coords Z hw py hn pn slots hi key
  exact put k hk y hy a (.inl ⟨kn,i,⟨y,key,yn,fun _ _ => Iff.rfl⟩,ia⟩)

variable (M : Structure.{u}) in
set_predicate RowLe_d / rowLe_m (I R f g) in M :=
  ⟪∀ i ∈ I, ∀ a c, entry_sat_l(i,a,f) → entry_sat_l(i,c,g) → entry_sat_l(a,c,R)⟫

theoremₛ row_order (labels : Cond_order_d M T R T) (hb : M.mem b T)
    (hp : M.mem p D) (lp : Level_d M w P b p n) (fp : M.IsSetFunctionFromTo pairs f I T)
    (rp : Records_d M I p f)
    (hq : M.mem q D) (lq : Level_d M w P b q n) (fq : M.IsSetFunctionFromTo pairs g I T)
    (rq : Records_d M I q g) :
    ent p q V ↔ RowLe_d M I R f g := by
  constructor
  · intro le i hi a c ia ic
    obtain_dep ⟨k,_,y,_,key⟩ := (slots i).mp hi
    obtain ⟨_,hk,_,hy⟩ := slot_coords Z hw py hn pn slots hi key
    exact ((sys.2.2 p q).mp le).2.2 k hk y hy a c (rp i hi k y key a ia) (rq i hi k y key c ic)
  intro le
  refine (sys.2.2 p q).mpr ⟨hp,hq,?_⟩
  intro k hk x hx a c pa qc
  have up {i v a c} (a' : Label_d M p i v a) (c' : Label_d M p i v c) := unique Z ((sys.2.1 p).mp hp).1 a' c'
  have uq {i v a c} (a' : Label_d M q i v a) (c' : Label_d M q i v c) := unique Z ((sys.2.1 q).mp hq).1 a' c'
  by_cases h : M.mem k n
  · obtain_dep ⟨i,hi,y,key,_,xy⟩ := slot_exists Z pn slots h x
    obtain ⟨_,_,_,hy⟩ := slot_coords Z hw py hn pn slots hi key
    obtain_dep ⟨d,_,id'⟩ := fp.2.2 i hi
    obtain_dep ⟨t,_,it⟩ := fq.2.2 i hi
    have ad := up (lp.2 k hk x hx y hy xy a pa) (rp i hi k y key d id')
    have ct := uq (lq.2 k hk x hx y hy xy c qc) (rq i hi k y key t it)
    exact ad.symm ▸ ct.symm ▸ le i hi d t id' it
  have ab := up pa (lp.1 k hk h x hx)
  have cb := uq qc (lq.1 k hk h x hx)
  rw [ab,cb]
  exact labels.refl b hb


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
