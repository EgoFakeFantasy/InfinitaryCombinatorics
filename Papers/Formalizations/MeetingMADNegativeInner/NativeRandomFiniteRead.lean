import Formalizations.MeetingMADNegativeInner.NativeRandomGridRead

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w K W F a A : M.Domain}

/-- All target values in finitely many dyadic rows are bounded in ω.
This is an actual finite range calculation for arbitrary internal a. -/
theoremₛ native_grid_initial_values_bound (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (fn : M.IsSetFunctionFromTo pairs F W w) (aw : M.mem a w) :
    ∃ r, M.mem r w ∧ ∀ i b p v, M.mem i a → KPair_d M p i b → M.mem p W →
      Entry_d M p v F → M.mem v r := by
  let ord := hw.isOrdinal kp
  obtain_dep ⟨L,rest⟩ := ZF.exists_restriction zf pairs K a
  have lf := rest.isSetFunctionFromTo grid.1 (ord.transitive.memberSubset aw)
  obtain_dep ⟨V,ran⟩ := ZF.exists_range_of_setFunction zf pairs lf.1 lf.2.1
  have vf : M.IsSetFunctionFromTo pairs L a V := by
    refine ⟨lf.1,lf.2.1,?_⟩
    intro i hi
    obtain_dep ⟨k,_,ik⟩ := lf.2.2 i hi
    exact ⟨k,(ran k).mpr ⟨i,ik⟩,ik⟩
  have finiteV := ZF.finite_image_l pairs zf hw ⟨a,aw,CantorMass.refl Z a⟩ vf
    (fun k hk => by obtain_dep ⟨i,ik⟩ := (ran k).mp hk; exact ⟨i,lf.input_mem_of_pairMember ik,ik⟩)
  have vw : M.MemberSubset V w := fun k hk => by
    obtain_dep ⟨i,ik⟩ := (ran k).mp hk
    exact lf.output_mem_of_pairMember ik
  obtain_dep ⟨m,mw,bound⟩ := ZF.finite_nat_bound_l pairs zf hw finiteV vw
  obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct zf pairs a m
  have finiteQ := ZF.finite_product_l pairs zf hw ⟨a,aw,CantorMass.refl Z a⟩
    ⟨m,mw,CantorMass.refl Z m⟩ prod
  obtainₛ T,law := ⟪p ∈ W | prefixToken_sat_l(a,p)⟫
  have tq : M.MemberSubset T Q := by
    intro p pt
    obtain_dep ⟨pw,i,ia,b,pair⟩ := (law p).mp pt
    obtain_dep ⟨j,_,k,c,jk,ck,key⟩ := (grid.2.2 p).mp pw
    obtain ⟨ei,eb⟩ := kpair_injective_l M key pair
    subst j
    subst c
    have ik := (rest.2 i k).mpr ⟨ia,jk⟩
    have kv := (ran k).mpr ⟨i,ik⟩
    exact (prod p).mpr ⟨i,ia,b,(ord.mem mw).transitive k (bound k kv) b ck,pair⟩
  obtain_dep ⟨r₀,rw,cap⟩ := finiteQ
  have tf : Finite_d pairs w T := ⟨r₀,rw,CantorMass.trans Z (CantorMass.inc Z tq) cap⟩
  obtain_dep ⟨G,rf⟩ := ZF.exists_restriction zf pairs F T
  have gf := rf.isSetFunctionFromTo fn (fun p hp => ((law p).mp hp).1)
  obtain_dep ⟨I,ranI⟩ := ZF.exists_range_of_setFunction zf pairs gf.1 gf.2.1
  have gi : M.IsSetFunctionFromTo pairs G T I := by
    refine ⟨gf.1,gf.2.1,?_⟩
    intro p hp
    obtain_dep ⟨v,_,pv⟩ := gf.2.2 p hp
    exact ⟨v,(ranI v).mpr ⟨p,pv⟩,pv⟩
  have finiteI := ZF.finite_image_l pairs zf hw tf gi
    (fun v hv => by obtain_dep ⟨p,pv⟩ := (ranI v).mp hv; exact ⟨p,gf.input_mem_of_pairMember pv,pv⟩)
  have iw : M.MemberSubset I w := fun v hv => by
    obtain_dep ⟨p,pv⟩ := (ranI v).mp hv
    exact gf.output_mem_of_pairMember pv
  obtain_dep ⟨r,rw,last⟩ := ZF.finite_nat_bound_l pairs zf hw finiteI iw
  refine ⟨r,rw,?_⟩
  intro i b p v ia pair pw pv
  have pt := (law p).mpr ⟨pw,i,ia,b,pair⟩
  exact last v ((ranI v).mpr ⟨p,(rf.2 p v).mpr ⟨pt,pv⟩⟩)

theorem native_actor_ideal_small (hw : M.IsOmega w) (mad : MadFamily_d pairs w A) {X}
    (ha : M.mem X A) : Mad.IdealSmall_d pairs w A X := by
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtainₛ L,law := ⟪{X,X}⟫
  have ins : ∀ x, M.mem x L ↔ M.mem x o ∨ x = X := fun x =>
    (law x).trans ⟨fun h => .inr (h.elim id id),
      fun h => h.elim (fun e => (empty x e).elim) Or.inl⟩
  refine ⟨(mad.2.1 X ha).1,L,fun x hx => (show x=X from ((law x).mp hx).elim id id) ▸ ha,
    ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) ins,o,ow,?_⟩
  exact fun m mX _ => ⟨X,(law X).mpr (.inl rfl),mX⟩

theorem native_finite_initial_ideal_small (hw : M.IsOmega w) {n s}
    (nw : M.mem n w) (succ : M.SuccessorOf s n) (sw : M.mem s w) :
    Mad.IdealSmall_d pairs w A s := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  refine ⟨(hw.isOrdinal kp).transitive.memberSubset sw,o,fun x hx => (empty x hx).elim,
    ZF.finite_empty_l pairs zf hw empty,n,nw,?_⟩
  intro m ms nm
  rcases (succ m).mp ms with mn | e
  · exact (KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem nw).transitive m mn n nm)).elim
  · have eq := Z.1.eq_of_same_members m n e
    exact (KP.mem_irrefl_d kp n (eq ▸ nm)).elim

#print axioms native_grid_initial_values_bound
#print axioms native_actor_ideal_small
#print axioms native_finite_initial_ideal_small
end Formalizations.MeetingMADNegativeInner