import Formalizations.MeetingMADNegativeGlobal.NativeDyadicArithmetic
import Formalizations.MeetingMADNegativeInner.NativePacketRankGeneric

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

include Z in
theorem product_insert_fixed {A B H a : M.Domain} (prod : M.IsCartesianProduct pairs H A B)
    (ha : M.mem a A) : M.CardinalLessOrEqual pairs B H := by
  obtainₛ f,fn,read := ⟪x ∈ B ↦ y ∈ H | kpair_sat_l(y,a,x)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,key⟩ := pairs.total a x
    exact ⟨y,key⟩
  case unique =>
    intro x hx y z hy hz
    exact kpair_unique_l M Z.1 hy hz
  case bound =>
    intro x y hx key
    exact (prod y).mpr ⟨a,ha,x,hx,key⟩
  refine ⟨f,fn,?_⟩
  intro x y z xz yz
  exact (kpair_injective_l M ((read x z).mp xz).2 ((read y z).mp yz).2).2

/-- Finite receipts from a single checked uniform-small condition
imply an actual final rank budget. Only finite model subsets are
pulled back, not the generic infinite branch. -/
theorem final_budget_from_receipts
    {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {w o a : M.Domain} (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (empty : ∀ x, ¬ M.mem x o) (ho : M.mem o w) (ha : M.mem a w)
    {f : N.Domain} (fn : N.IsSetFunctionFromTo (pairing C) f (e w) (e w))
    (zero : ∀ i, N.mem i (e a) → Entry_d N i (e o) f)
    (receipts : ∀ n, M.mem n w → M.MemberSubset a n →
      ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ PacketScaledTail_d pairs w h o a n ∧
        ∀ i r, N.mem i (e n) → ¬ N.mem i (e a) →
          (Entry_d N i r (e h) ↔ Entry_d N i r f)) :
    DyadicBudget_d (pairing C) (e w) f := by
  let zn := ZFC.models_zf_l C
  let nkp := ZF.modelsKP zn
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  obtain_dep ⟨one,onesu,hone⟩ := hw.1.2 o ho
  have empty' : ∀ x, ¬ N.mem x (e o) := fun x hx => by
    obtain ⟨z,hz,_⟩ := (full o x).mp hx
    exact empty z hz
  refine ⟨fn,e one,mem.mpr hone,?_⟩
  intro n' hn'
  obtain ⟨n,hn,rfl⟩ := (full w n').mp hn'
  obtain_dep ⟨X,mass⟩ := dyadic_mass_exists C nat fn hn'
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  have pow' := image_finite_power Z C e inj full hw nat hn pow
  obtain_dep ⟨H,prod⟩ := ZF.exists_cartesianProduct zn (pairing C) (e one) (e P)
  refine ⟨X,e P,H,mass,pow',prod,?_⟩
  have ord := hw.isOrdinal kp
  by_cases an : M.MemberSubset a n
  · obtain_dep ⟨g,gf,scaled,agree⟩ := receipts n hn an
    obtain_dep ⟨_,R,P₀,J,H₀,code,pow₀,powJ,prod₀,cap⟩ := scaled
    have eq := Z.1.eq_of_same_members P₀ P (fun x => (pow₀ x).trans (pow x).symm)
    subst P₀
    have oJ := (powJ o).mpr (fun x hx => (empty x hx).elim)
    have bound : M.CardinalLessOrEqual pairs R P :=
      CantorMass.trans Z (product_insert_fixed Z prod₀ oJ) cap
    have sub : N.MemberSubset X (e R) := by
      intro p hp
      obtain_dep ⟨i,hi,r,c,B,q,ir,cr,bn,ij,cq,iq⟩ := (mass p).mp hp
      have notpre : ¬N.mem i (e a) := fun ia =>
        empty' c (fn.1.2 i r (e o) ir (zero i ia) ▸ cr)
      have ir' := (agree i r hi notpre).mpr ir
      obtain_dep ⟨i₀,r₀,ir₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full ir'
      obtain ⟨c₀,cr₀,rfl⟩ := (full r₀ c).mp cr
      obtain_dep ⟨B₀,bn₀,rfl⟩ := image_finite_subset_pull_l zf zn e inj full hw nat hn bn
      obtain_dep ⟨q₀,cq₀⟩ := pairs.total c₀ B₀
      have eq := kpair_unique_l N C.1 (image_kpair_l e full cq₀) cq
      subst q
      obtain_dep ⟨p₀,iq₀⟩ := pairs.total i₀ q₀
      have eq := kpair_unique_l N C.1 (image_kpair_l e full iq₀) iq
      subst p
      apply mem.mpr
      refine (code p₀).mpr ⟨⟨i₀,mem.mp hi,r₀,c₀,B₀,q₀,ir₀,cr₀,bn₀,
        fun j hj => mem.mp (ij (e j) (mem.mpr hj)),cq₀,iq₀⟩,?_⟩
      rintro ⟨j,hj,q,key⟩
      have eq := (kpair_injective_l M key iq₀).1
      subst j
      exact notpre (mem.mpr hj)
    obtain ⟨j,jj⟩ := bound
    have bound' : N.CardinalLessOrEqual (pairing C) (e R) (e P) := ⟨e j,image_injection_l e inj full jj⟩
    exact CantorMass.trans C (ZF.exists_inclusionInjection zn (pairing C) sub)
      (CantorMass.trans C bound' (product_insert_fixed C prod (mem.mpr onesu.predecessor_mem)))
  · have na : M.MemberSubset n a := by
      rcases ord.compare_eq_l Z.1 ha hn with eq | lt | gt
      · exact (an (eq ▸ fun _ h => h)).elim
      · exact (an ((ord.mem hn).transitive.memberSubset lt)).elim
      · exact (ord.mem ha).transitive.memberSubset gt
    have no p (hp : N.mem p X) : False := by
      obtain_dep ⟨i,hi,r,c,B,q,ir,cr,_,_,_,_⟩ := (mass p).mp hp
      obtain ⟨i₀,hi₀,rfl⟩ := (full n i).mp hi
      exact empty' c (fn.1.2 (e i₀) r (e o) ir (zero (e i₀) (mem.mpr (na i₀ hi₀))) ▸ cr)
    exact ZF.exists_inclusionInjection zn (pairing C) (fun p hp => (no p hp).elim)

#print axioms product_insert_fixed
#print axioms final_budget_from_receipts
end Formalizations.MeetingMADNegativeGlobal
