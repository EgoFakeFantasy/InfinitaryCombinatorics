import FiniteSeparation

/-! Finite lookup patterns on an index set of size at most the continuum. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open CantorMass

variable (M : Structure.{u}) in
/-- A code consists of a length and a lookup relation. Ignore keys
with conflicting answers, even for ill-formed lookup relations. -/
set_predicate Answer_d / answer_m (E c i s) in M :=
  ⟪∃ m G x t, kpair_sat_l(c,m,G) ∧ entry_sat_l(i,x,E) ∧ t ⊆ m ∧
    CantorMass.agree_sat_l(m,t,x) ∧ entry_sat_l(t,s,G) ∧
    ∀ r, entry_sat_l(t,r,G) → Formula.satisfies_extensionalEq_iff_eq(s,r)⟫

theoremₛ answer_unique (names : M.IsSetInjectionFromTo pairs E I P)
    (first : Answer_d M E c i s) (second : Answer_d M E c i r) : s = r := by
  obtain_dep ⟨m,G,x,t,key,ix,tm,tx,_,law⟩ := first
  obtain_dep ⟨n,H,y,u,key',iy,un,uy,ur,_⟩ := second
  obtain ⟨rfl,rfl⟩ := pairs.injective key key'
  have eq := names.1.1.2 i x y ix iy
  subst y
  have eq' := same_on Z (link tx (flip uy)) tm un
  subst u
  exact law r ur

/-- Compress a finite assignment into a finite table on finite
subsets of ω. Its range is taken in the ground model. -/
theoremₛ encode (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w B)
    (rect : prod W B S) (power : pow P w) (names : M.IsSetInjectionFromTo pairs E I P)
    (sub : M.MemberSubset A I) (small : fin A) (fg : M.IsSetFunctionFromTo pairs g A S) :
    ∃ m G, M.mem m w ∧ M.MemberSubset G W ∧ fin G ∧
      ∀ c, KPair_d M c m G → ∀ i s, ent i s g → Answer_d M E c i s := by
  obtain_dep ⟨m,hm,sep⟩ := distinguish Z hw power names sub small
  obtainₛ f,fn,read := ⟪i ∈ A ↦ p ∈ W | ∃ x s t, entry_sat_l(i,x,E) ∧ entry_sat_l(i,s,g) ∧
    t ⊆ m ∧ CantorMass.agree_sat_l(m,t,x) ∧ kpair_sat_l(p,t,s)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,_,ix⟩ := names.1.2.2 i (sub i hi)
    obtain_dep ⟨s,_,is'⟩ := fg.2.2 i hi
    obtain_dep ⟨t,_,tm,_,_,p⟩ := decompose Z m x
    obtain_dep ⟨v,key⟩ := pairs.total t s
    exact ⟨v,x,s,t,ix,is',tm,patch_on p,key⟩
  case unique =>
    rintro i _ p q ⟨x,s,t,ix,ig,tm,tx,k⟩ ⟨y,r,u,iy,ir,um,uy,l⟩
    have eq := names.1.1.2 i x y ix iy
    have eq' := fg.1.2 i s r ig ir
    subst y r
    have eq := same_on Z (link tx (flip uy)) tm um
    subst u
    exact kpair_unique_l M Z.1 k l
  case bound =>
    rintro i p _ ⟨_,s,t,_,ig,tm,_,key⟩
    exact (rect p).mpr ⟨t,block_of_sub Z hw blocks hm tm,s,fg.output_mem_of_pairMember ig,key⟩
  obtainₛ G,ran := ⟪ranₛ(f)⟫
  have gw : M.MemberSubset G W := fun p h =>
    ((ran p).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨k,hk,ak⟩ := small
  refine ⟨m,G,hm,gw,⟨k,hk,small_range Z ((hw.isOrdinal kp).mem hk) ak fn.1 fn.2.1 ran⟩,?_⟩
  intro c key i s is'
  obtain_dep ⟨p,_,ip⟩ := fn.2.2 i (fg.input_mem_of_pairMember is')
  obtain_dep ⟨hi,x,r,t,ix,ir,tm,tx,ts⟩ := (read i p).mp ip
  have eq := fg.1.2 i s r is' ir
  subst r
  refine ⟨m,G,x,t,key,ix,tm,tx,⟨p,ts,(ran p).mpr ⟨i,ip⟩⟩,?_⟩
  rintro u ⟨q,tu,hq⟩
  obtain_dep ⟨j,jq⟩ := (ran q).mp hq
  obtain_dep ⟨hj,y,v,a,jy,jv,_,ay,av⟩ := (read j q).mp jq
  obtain ⟨rfl,rfl⟩ := pairs.injective tu av
  have same := sep i j x y hi hj ix jy (link (flip tx) ay)
  subst j
  exact fg.1.2 i s u is' jv

/-- The countable family of partial selectors is fixed before the
finite domain and its labels are supplied. -/
theoremₛ patterns (hw : M.IsOmega w) (power : pow P w)
    (names : M.IsSetInjectionFromTo pairs E I P) (count : card S w) :
    ∃ L, card L w ∧ ∀ A, M.MemberSubset A I → fin A →
      ∀ g, M.IsSetFunctionFromTo pairs g A S →
        ∃ c, M.mem c L ∧ ∀ i s, ent i s g → Answer_d M E c i s := by
  obtain_dep ⟨B,blocks,small⟩ := Mad.Blocks.space Z hw
  obtainₛ W,rect := ⟪B × S⟫ using pairs
  have tiny := ZF.countable_product_l pairs zf hw small count rect
  have id' := CantorMass.refl Z w
  obtain_dep ⟨Q,sub,size⟩ := ZF.finite_family_space_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw,id'⟩ tiny
  obtainₛ L,tags := ⟪w × Q⟫ using pairs
  refine ⟨L,ZF.countable_product_l pairs zf hw id' size tags,?_⟩
  intro A ai fa g fg
  obtain_dep ⟨m,G,hm,gw,fg',law⟩ := encode Z hw blocks rect power names ai fa fg
  obtain_dep ⟨c,key⟩ := pairs.total m G
  exact ⟨c,(tags c).mpr ⟨m,hm,G,(sub G).mpr ⟨gw,fg'⟩,key⟩,law c key⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
