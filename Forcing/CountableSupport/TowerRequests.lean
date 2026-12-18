import TowerDecisions

/-! From a strong finite intersection family to finitely compatible requests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

variable (M : Structure.{u}) in
set_predicate Request_d / request_m (B i x) in M :=
  ⟪∀ z A m, entry_sat_l(i,z,B) → kpair_sat_l(z,A,m) → x ∈ A ∧ m ∈ x⟫

def Compatible (I : kpair_convention_l.Interpretation M) (w p B : M.Domain) : Prop :=
  ∀ U, M.MemberSubset U p → Finite_d I w U →
    Along I w w (fun n => ∃ x, M.mem x n ∧ ∀ i, M.mem i U → Request_d M B i x)

theoremₛ p_infinite (hw : M.IsOmega w) (pn : PAt_d pairs w p) : M.IsInfiniteCardinal pairs w p := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  exact ⟨pn.1,ZF.exists_inclusionInjection zf pairs
    (pn.1.1.transitive.memberSubset (p_large Z hw power pn))⟩

private theoremₛ compatible (hw : M.IsOmega w) (center : Fi_free_centered_d pairs w w S)
    (box : prod X S w) (fn : func B p X) : Compatible pairs w p B := by
  intro U sub fu
  have read i (hi : M.mem i U) : ∃ z A m, ent i z B ∧ KPair_d M z A m := by
    obtain_dep ⟨z,hz,iz⟩ := fn.2.2 i (sub i hi)
    obtain_dep ⟨A,_,m,_,r⟩ := (box z).mp hz
    exact ⟨z,A,m,iz,r⟩
  obtainₛ f,ff,left := ⟪i ∈ U ↦ A ∈ S | ∃ z m, entry_sat_l(i,z,B) ∧ kpair_sat_l(z,A,m)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨z,A,m,iz,r⟩ := read i hi
    exact ⟨A,z,m,iz,r⟩
  case unique =>
    rintro i _ A C ⟨z,m,iz,r⟩ ⟨y,n,iy,t⟩
    have eq := fn.1.2 i z y iz iy
    subst y
    exact (kpair_injective_l M r t).1
  case bound =>
    rintro i A _ ⟨z,m,iz,r⟩
    obtain_dep ⟨C,hc,k,_,t⟩ := (box z).mp (fn.output_mem_of_pairMember iz)
    exact (kpair_injective_l M t r).1 ▸ hc
  obtainₛ g,fg,right := ⟪i ∈ U ↦ m ∈ w | ∃ z A, entry_sat_l(i,z,B) ∧ kpair_sat_l(z,A,m)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨z,A,m,iz,r⟩ := read i hi
    exact ⟨m,z,A,iz,r⟩
  case unique =>
    rintro i _ m k ⟨z,A,iz,r⟩ ⟨y,C,iy,t⟩
    have eq := fn.1.2 i z y iz iy
    subst y
    exact (kpair_injective_l M r t).2
  case bound =>
    rintro i m _ ⟨z,A,iz,r⟩
    obtain_dep ⟨C,_,k,hk,t⟩ := (box z).mp (fn.output_mem_of_pairMember iz)
    exact (kpair_injective_l M t r).2 ▸ hk
  obtainₛ V,rv := ⟪ranₛ(f)⟫
  obtainₛ L,rl := ⟪ranₛ(g)⟫
  obtain_dep ⟨b,hb,small⟩ := ZF.finite_nat_bound_l pairs zf hw
    (finite_range Z hw fu ⟨fg.1,fg.2.1⟩ rl) (fun k hk =>
      ((rl k).mp hk).elim fun _ e => fg.output_mem_of_pairMember e)
  obtain_dep ⟨T,meet⟩ := fi_meet_l zf w V
  have big := center T ⟨V,fun A ha => ((rv A).mp ha).elim fun _ e => ff.output_mem_of_pairMember e,
    finite_range Z hw fu ⟨ff.1,ff.2.1⟩ rv,meet⟩
  obtain_dep ⟨x,hx,bx⟩ := (infinite_iff Z hw (X := T) (fun x h => ((meet x).mp h).1)).mp big b hb
  obtain ⟨xw,inAll⟩ := (meet x).mp hx
  apply Along.mono Z (later Z hw xw)
  intro n xn
  refine ⟨x,xn,?_⟩
  intro i hi z A m iz r
  have av := (rv A).mpr ⟨i,(left i A).mpr ⟨hi,z,m,iz,r⟩⟩
  have ml := (rl m).mpr ⟨i,(right i m).mpr ⟨hi,z,A,iz,r⟩⟩
  exact ⟨inAll A av,((hw.isOrdinal kp).mem xw).transitive b bx m (small m ml)⟩

/-- Put every member of S together with every lower bound into the list.
This forces the range of any successful selector to be infinite. -/
theoremₛ requests (hw : M.IsOmega w) (pn : PAt_d pairs w p) (size : card S p)
    (bad : Sp_p_witness_d pairs w S) :
    ∃ B, Compatible pairs w p B ∧ ∀ A, M.mem A S → ∀ m, M.mem m w →
      ∃ i, M.mem i p ∧ ∀ x, Request_d M B i x → M.mem x A ∧ M.mem m x := by
  have ne : ∃ A, M.mem A S := Classical.byContradiction fun no =>
    bad.2.2 ⟨w,omega_live Z hw,fun A ha => (no ⟨A,ha⟩).elim⟩
  obtain_dep ⟨A,ha⟩ := ne
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtainₛ X,box := ⟪S × w⟫ using pairs
  have big := p_infinite Z hw pn
  obtain_dep ⟨e,he⟩ := ZF.infinite_product_l pairs zf hw big size big.2 box
  obtain_dep ⟨z,t⟩ := (pairs).total A o
  obtain_dep ⟨B,fn,back⟩ := ZF.injection_retract_l pairs zf he (fun _ => id)
    ((box z).mpr ⟨A,ha,o,ho,t⟩)
  refine ⟨B,compatible Z hw bad.2.1 box fn,?_⟩
  intro C hc m hm
  obtain_dep ⟨v,r⟩ := (pairs).total C m
  obtain_dep ⟨i,hi,vi⟩ := he.1.2.2 v ((box v).mpr ⟨C,hc,m,hm,r⟩)
  exact ⟨i,hi,fun x ok => ok v C m (back v i vi) r⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
