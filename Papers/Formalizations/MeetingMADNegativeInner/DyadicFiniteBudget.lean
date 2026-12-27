import Formalizations.MeetingMADNegativeInner.DyadicIdealClosure

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w K W X : M.Domain}

include Z in
/-- Appending a first marker to a tail subset codes its rank uniquely. -/
theorem dyadic_first_marker_unique {n i j B C A : M.Domain} (on : M.IsOrdinal n)
    (_hi : M.mem i n) (hj : M.mem j n)
    (bl : ∀ x, M.mem x B → M.mem i x) (cl : ∀ x, M.mem x C → M.mem j x)
    (insB : ∀ x, M.mem x A ↔ M.mem x B ∨ x = i)
    (insC : ∀ x, M.mem x A ↔ M.mem x C ∨ x = j) : i = j ∧ B = C := by
  have ia := (insB i).mpr (.inr rfl)
  have ja := (insC j).mpr (.inr rfl)
  have eq : i = j := by
    rcases (insC i).mp ia with ic | e
    · have ji := cl i ic
      rcases (insB j).mp ja with jb | e
      · exact (KP.mem_irrefl_d kp j ((on.mem hj).transitive i (bl j jb) j ji)).elim
      · exact e.symm
    · exact e
  subst j
  refine ⟨rfl,Z.1.eq_of_same_members B C (fun x => ?_)⟩
  constructor
  · intro xb
    rcases (insC x).mp ((insB x).mpr (.inl xb)) with h | h
    · exact h
    · exact (KP.mem_irrefl_d kp i (h ▸ bl x xb)).elim
  · intro xc
    rcases (insB x).mp ((insC x).mpr (.inl xc)) with h | h
    · exact h
    · exact (KP.mem_irrefl_d kp i (h ▸ cl x xc)).elim

/-- Uniformly finite row charges have a dyadic budget. The literal
injection sends (i,a,B) to (a,{i}∪B), with i the unique first marker. -/
theorem dyadic_uniform_budget {f L : M.Domain} (hw : M.IsOmega w) (hL : M.mem L w)
    (fn : M.IsSetFunctionFromTo pairs f w w)
    (bound : ∀ i r, Entry_d M i r f → M.MemberSubset r L) : DyadicBudget_d pairs w f := by
  refine ⟨fn,L,hL,fun n hn => ?_⟩
  obtain ⟨T,code⟩ := dyadic_mass_exists Z hw fn hn
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨H,prod⟩ := ZF.exists_cartesianProduct zf pairs L P
  obtainₛ F,inj,edge := ⟪p ∈ T ↦ v ∈ H | ∃ i ∈ n, ∃ r a B q C,
    entry_sat_l(i,r,f) ∧ a ∈ r ∧ B ⊆ n ∧ (∀ j ∈ B, i ∈ j) ∧
    kpair_sat_l(q,a,B) ∧ kpair_sat_l(p,i,q) ∧ (∀ x, x ∈ C ↔ x ∈ B ∨ x = i) ∧ kpair_sat_l(v,a,C)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨i,hi,r,a,B,q,ir,ar,bn,bl,aq,iq⟩ := (code p).mp hp
    obtain_dep ⟨C,hC⟩ := KP.exists_insert kp B i
    obtain_dep ⟨v,va⟩ := pairs.total a C
    exact ⟨v,i,hi,r,a,B,q,C,ir,ar,bn,bl,aq,iq,hC,va⟩
  case unique =>
    rintro p _ v v' ⟨i,hi,r,a,B,q,C,ir,ar,bn,bl,aq,iq,hC,va⟩
      ⟨i',hi',r',a',B',q',C',ir',ar',bn',bl',aq',iq',hC',va'⟩
    obtain ⟨ei,eq⟩ := kpair_injective_l M iq iq'
    subst i'
    subst q'
    obtain ⟨ea,eB⟩ := kpair_injective_l M aq aq'
    subst a'
    subst B'
    have eC := Z.1.eq_of_same_members C C' (fun x => (hC x).trans (hC' x).symm)
    subst C'
    exact kpair_unique_l M Z.1 va va'
  case bound =>
    rintro p v _ ⟨i,hi,r,a,B,q,C,ir,ar,bn,bl,aq,iq,hC,va⟩
    exact (prod v).mpr ⟨a,bound i r ir a ar,C,(pow C).mpr
      (fun x hx => ((hC x).mp hx).elim (bn x) (fun e => e.symm ▸ hi)),va⟩
  refine ⟨T,P,H,code,pow,prod,F,inj,fun p p' v pv p'v => ?_⟩
  obtain ⟨i,hi,r,a,B,q,C,ir,ar,bn,bl,aq,iq,hC,va⟩ := ((edge p v).mp pv).2
  obtain ⟨i',hi',r',a',B',q',C',ir',ar',bn',bl',aq',iq',hC',va'⟩ := ((edge p' v).mp p'v).2
  obtain ⟨ea,eC⟩ := kpair_injective_l M va va'
  subst a'
  subst C'
  obtain ⟨ei,eB⟩ := dyadic_first_marker_unique Z (hw.members_areOrdinals kp n hn) hi hi' bl bl' hC hC'
  subst i'
  subst B'
  have eq := kpair_unique_l M Z.1 aq aq'
  subst q'
  exact kpair_unique_l M Z.1 iq iq'

theorem dyadic_small_uniform {L : M.Domain} (hw : M.IsOmega w) (hL : M.mem L w)
    (sub : M.MemberSubset X W) (bound : ∀ i k, Entry_d M i k K →
      ∃ R, DyadicSection_d M X k i R ∧ M.CardinalLessOrEqual pairs R L) :
    DyadicSmall_d pairs w K W X := by
  let φ : BinarySchema 1 := {code := closedₛ Formula.extensionalEq .newest (.bound 2)}
  let ρ := (Definable.nilEnv L).push L
  have read i r : φ.denote ρ i r ↔ r = L := by
    simp only [φ,schema_eval,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=w)
    (fun i hi => ⟨L,hL,(read i L).mpr rfl⟩)
  have constant i r (ir : Entry_d M i r f) := (read i r).mp (law i r ir)
  exact ⟨sub,f,dyadic_uniform_budget Z hw hL fn (fun i r ir => constant i r ir ▸ fun _ h => h),
    fn,fun i k r ik ir => (constant i r ir).symm ▸ bound i k ik⟩

/-- Each row of a finite subset embeds into the subset itself, so one
actual finite ordinal bounds all its row cardinalities. -/
theorem dyadic_small_finite (hw : M.IsOmega w) (sub : M.MemberSubset X W)
    (fin : Finite_d pairs w X) : DyadicSmall_d pairs w K W X := by
  obtain ⟨L,hL,G,hG⟩ := fin
  refine dyadic_small_uniform Z hw hL sub (fun i k ik => ?_)
  obtain ⟨R,hR⟩ := dyadic_section_exists Z X i k
  obtainₛ F,fn,read := ⟪a ∈ R ↦ p ∈ X | kpair_sat_l(p,i,a)⟫ using pairs
  case total =>
    intro a ha
    obtain ⟨_,p,px,pa⟩ := (hR a).mp ha
    exact ⟨p,pa⟩
  case unique =>
    intro a _ p q pa qa
    exact kpair_unique_l M Z.1 pa qa
  case bound =>
    intro a p ha pa
    obtain ⟨_,q,qx,qa⟩ := (hR a).mp ha
    exact (kpair_unique_l M Z.1 qa pa) ▸ qx
  have inj : M.IsSetInjective pairs F := fun a b p ap bp =>
    (kpair_injective_l M ((read a p).mp ap).2 ((read b p).mp bp).2).2
  exact ⟨R,hR,ZF.exists_compositionInjection zf pairs ⟨fn,inj⟩ hG⟩

/-- If all sections have at most one element, the set is small. -/
theorem dyadic_small_one_per_row (hw : M.IsOmega w) (sub : M.MemberSubset X W)
    (one : ∀ i a b p q, M.mem p X → M.mem q X → KPair_d M p i a → KPair_d M q i b → a = b) :
    DyadicSmall_d pairs w K W X := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨s,succ,hs⟩ := hw.1.2 o ho
  refine dyadic_small_uniform Z hw hs sub (fun i k ik => ?_)
  obtain ⟨R,hR⟩ := dyadic_section_exists Z X i k
  obtainₛ F,fn,read := ⟪a ∈ R ↦ v ∈ s | v = o⟫ using pairs
  case bound => exact fun _ _ _ e => e.symm ▸ succ.predecessor_mem
  refine ⟨R,hR,F,fn,fun a b v av bv => ?_⟩
  obtain ⟨_,p,px,pa⟩ := (hR a).mp (fn.input_mem_of_pairMember av)
  obtain ⟨_,q,qx,qb⟩ := (hR b).mp (fn.input_mem_of_pairMember bv)
  exact one i a b p q px qx pa qb

end Formalizations.MeetingMADNegativeInner
