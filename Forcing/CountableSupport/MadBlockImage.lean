import MadBlockTest
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import FrechetPreservation

/-! Finite blocks, gap tests and full embeddings. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

section
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)

include inj all in
/-- Internally finite subsets of any checked set are old, even for
nonstandard finite sizes. The ambient set may be uncountable. -/
theoremₛ finite_pull (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    {s} (sub : N.MemberSubset s (e A)) (small : Finite_d (pairing C) (e w) s) :
    ∃ a, M.MemberSubset a A ∧ Finite_d pairs w a ∧ e a = s := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  obtain_dep ⟨n,hn,size⟩ := small
  have z := ZFC.models_zf_l C
  obtain_dep ⟨m,g,hm,_,bij⟩ := ZF.small_enumeration_l (pairing C) z
    (ZF.omega_cardinal_l (pairing C) z nat) hn size
  have fn : N.IsSetFunctionFromTo (pairing C) g m (e A) := by
    refine ⟨bij.1.1.1,bij.1.1.2.1,?_⟩
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := bij.1.1.2.2 i hi
    exact ⟨x,sub x hx,ix⟩
  obtain_dep ⟨k,f,hk,ff,rfl,rfl⟩ := image_finite_function_pull_l zf z e inj all hw nat hm fn
  obtainₛ a,ran := ⟪ranₛ(f)⟫
  have count := small_range Z ((hw.isOrdinal kp).mem hk)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) ff.1 ff.2.1 ran
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  refine ⟨a,(fun x hx => ((ran x).mp hx).elim fun _ h => ff.output_mem_of_pairMember h),
    ⟨k,hk,count⟩,C.1.eq_of_same_members (e a) s (fun y => ⟨?_,?_⟩)⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (all a y).mp hy
    obtain_dep ⟨i,ix⟩ := (ran x).mp hx
    exact bij.1.1.output_mem_of_pairMember ((edge _ _ _).mp ix)
  intro hy
  obtain ⟨x,_,rfl⟩ := (all A y).mp (sub y hy)
  obtain_dep ⟨t,ht,tx⟩ := bij.2 (e x) hy
  obtain ⟨i,_,rfl⟩ := (all k t).mp ht
  exact mem.mpr ((ran x).mpr ⟨i,(edge _ _ _).mpr tx⟩)

include inj all in
/-- The universe of finite subsets of ω transports exactly. Pull back
the internal enumeration, including its (possibly nonstandard) length. -/
theoremₛ image_space (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (blocks : Space pairs w D) : Space (pairing C) (e w) (e D) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  intro s
  constructor
  · intro hs
    obtain ⟨a,ha,rfl⟩ := (all D s).mp hs
    obtain_dep ⟨sub,n,hn,f,hf⟩ := (blocks a).mp ha
    exact ⟨(subset_iff e inj all).mpr sub,e n,mem.mpr hn,e f,image_injection_l e inj all hf⟩
  rintro ⟨sub,size⟩
  obtain_dep ⟨a,inc,fin,rfl⟩ := finite_pull Z C e inj all hw nat sub size
  exact mem.mpr ((blocks a).mpr ⟨inc,fin⟩)

include inj all in
theoremₛ gap_iff : Gap_d N (e L) (e i) (e n) (e a) ↔ Gap_d M L i n a := by
  have mem {u v} : N.mem (e u) (e v) ↔ M.mem u v := image_member_l e inj all
  constructor
  · rintro ⟨y,hy,iy,no,out⟩
    obtain ⟨m,hm,rfl⟩ := (all n y).mp hy
    exact ⟨m,hm,mem.mp iy,fun h => no (mem.mpr h),fun x hx h => out _ (mem.mpr hx) (mem.mpr h)⟩
  rintro ⟨m,hm,im,no,out⟩
  refine ⟨e m,mem.mpr hm,mem.mpr im,fun h => no (mem.mp h),?_⟩
  intro y hy h
  obtain ⟨x,hx,rfl⟩ := (all L y).mp hy
  exact out x hx (mem.mp h)

include inj all in
theoremₛ reflect_gaps {Y : N.Domain} (bad : Gaps_d (pairing C) (e w) (e A) Y)
    (sub : ∀ x, M.mem x S → N.mem (e x) Y) : Gaps_d pairs w A S := by
  have mem {u v} : N.mem (e u) (e v) ↔ M.mem u v := image_member_l e inj all
  rintro L la ⟨k,hk,f,hf⟩ i hi
  obtain_dep ⟨y,hy,test⟩ := bad _ ((subset_iff e inj all).mpr la)
    ⟨e k,mem.mpr hk,e f,image_injection_l e inj all hf⟩ _ (mem.mpr hi)
  obtain ⟨n,hn,rfl⟩ := (all w y).mp hy
  exact ⟨n,hn,fun x hx => (gap_iff e inj all).mp (test _ (sub x hx))⟩

end

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
