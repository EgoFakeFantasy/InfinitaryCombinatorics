import Formalizations.MeetingMADNegativeInner.NativeDyadic
import Formalizations.MeetingMADNegativeGlobal.NativeLaverMenus
import YesMetaZFC.Model.SetTheory.Internal.FiniteSubsetImage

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
variable {w f n : M.Domain}

section Image
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N.IsOmega (e w))
include Z C inj full hw nat

theorem image_finite_power {P : M.Domain} (hn : M.mem n w)
    (pow : M.IsPowerSetOf P n) : N.IsPowerSetOf (e P) (e n) := by
  intro B
  constructor
  · intro hB x hx
    obtain ⟨T,hT,rfl⟩ := (full P B).mp hB
    obtain ⟨x₀,hx₀,rfl⟩ := (full T x).mp hx
    exact (image_member_l e inj full).mpr ((pow T).mp hT x₀ hx₀)
  · intro sub
    obtain_dep ⟨T,ts,rfl⟩ := image_finite_subset_pull_l zf (ZFC.models_zf_l C)
      e inj full hw nat hn sub
    exact (image_member_l e inj full).mpr ((pow T).mpr ts)

/-- Exact finite dyadic tokens are preserved even across nonstandard
model forcings. Every finite tail subset is pulled back before use. -/
theorem image_dyadic_mass (hn : M.mem n w)
    (_fn : M.IsSetFunctionFromTo pairs f w w)
    {X : M.Domain} (mass : DyadicMassCode_d M f n X) :
    DyadicMassCode_d N (e f) (e n) (e X) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  intro p
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩ := (full X p).mp hp
    obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,ij,aq,iq⟩ := (mass v).mp hv
    refine ⟨e i,mem.mpr hi,e r,e a,e B,e q,(edge _ _ _).mp ir,
      mem.mpr ar,?_,?_,image_kpair_l e full aq,image_kpair_l e full iq⟩
    · intro j hj
      obtain ⟨j₀,hj₀,rfl⟩ := (full B j).mp hj
      exact mem.mpr (bn j₀ hj₀)
    · intro j hj
      obtain ⟨j₀,hj₀,rfl⟩ := (full B j).mp hj
      exact mem.mpr (ij j₀ hj₀)
  · rintro ⟨i,hi,r,a,B,q,ir,ar,bn,ij,aq,iq⟩
    obtain_dep ⟨i₀,r₀,ir₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full ir
    obtain ⟨a₀,ha₀,rfl⟩ := (full r₀ a).mp ar
    obtain_dep ⟨B₀,bs,rfl⟩ := image_finite_subset_pull_l zf (ZFC.models_zf_l C)
      e inj full hw nat hn bn
    obtain_dep ⟨q₀,key⟩ := pairs.total a₀ B₀
    have eq := kpair_unique_l N C.1 (image_kpair_l e full key) aq
    subst q
    obtain_dep ⟨v,iv⟩ := pairs.total i₀ q₀
    have eq := kpair_unique_l N C.1 (image_kpair_l e full iv) iq
    subst p
    apply mem.mpr
    exact (mass v).mpr ⟨i₀,mem.mp hi,r₀,a₀,B₀,q₀,ir₀,ha₀,bs,
      fun j hj => mem.mp (ij (e j) (mem.mpr hj)),key,iv⟩

theorem image_dyadic_budget (bud : DyadicBudget_d pairs w f) :
    DyadicBudget_d (pairing C) (e w) (e f) := by
  obtain_dep ⟨fn,K,hK,bound⟩ := bud
  refine ⟨image_function_l e inj full fn,e K,(image_member_l e inj full).mpr hK,?_⟩
  intro i hi
  obtain ⟨n,hn,rfl⟩ := (full w i).mp hi
  obtain_dep ⟨X,P,H,mass,pow,prod,j,jj⟩ := bound n hn
  exact ⟨e X,e P,e H,image_dyadic_mass Z C e inj full hw nat hn fn mass,
    image_finite_power Z C e inj full hw nat hn pow,image_product_l e inj full prod,
    e j,image_injection_l e inj full jj⟩

end Image

/-- A natural successor width function is an actual Laver budget. -/
theorem successor_laver_budget (hw : M.IsOmega w)
    {h : M.Domain} (fn : M.IsSetFunctionFromTo pairs h w w)
    (next : ∀ i r, Entry_d M i r h → M.SuccessorOf r i) :
    Narrow.Budget_d pairs w h := by
  refine ⟨⟨fn,fun i r ir => ⟨i,(next i r ir).predecessor_mem⟩⟩,?_⟩
  intro m hm
  refine ⟨m,hm,?_⟩
  intro i hi ni
  obtain_dep ⟨r,hr,ir⟩ := fn.2.2 i hi
  refine ⟨r,hr,ir,(next i r ir m).mpr ?_⟩
  rcases ((hw.isOrdinal kp).mem hm).trichotomy Z.1 ((hw.isOrdinal kp).mem hi) (KP.difference_exists_d kp) (KP.intersection_exists_d kp m i) with eq | lt | gt
  · exact Or.inr eq
  · exact Or.inl lt
  · exact (ni gt).elim

theorem successor_width_exists (hw : M.IsOmega w) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧
      (∀ i r, Entry_d M i r h → M.SuccessorOf r i) ∧ Narrow.Budget_d pairs w h := by
  obtainₛ h,fn,read := ⟪i ∈ w ↦ r ∈ w | Formula.satisfies_isSuccessor_iff(r,i)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨r,su,hr⟩ := hw.1.2 i hi
    exact ⟨r,su⟩
  case unique =>
    intro i hi r q sr sq
    exact sr.eq Z.1 sq
  case bound =>
    intro i r hi sr
    obtain_dep ⟨q,sq,hq⟩ := hw.1.2 i hi
    exact sr.eq Z.1 sq ▸ hq
  have next i r ir := ((read i r).mp ir).2
  exact ⟨h,fn,next,successor_laver_budget Z hw fn next⟩

variable (M : Structure.{u}) in
set_predicate SuccessorTokenCode_d / successorTokenCode_m (f n o one p x) in M :=
  ⟪∃ i ∈ n, ∃ r a B q v S, entry_sat_l(i,r,f) ∧ a ∈ r ∧ B ⊆ n ∧
    (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(q,a,B) ∧ kpair_sat_l(p,i,q) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(a,i) ∧ Formula.satisfies_extensionalEq_iff_eq(v,one)) ∨ (a ∈ i ∧ Formula.satisfies_extensionalEq_iff_eq(v,o))) ∧
    (∀ j, j ∈ S ↔ Formula.satisfies_extensionalEq_iff_eq(j,a) ∨ Formula.satisfies_extensionalEq_iff_eq(j,i) ∨ j ∈ B) ∧ kpair_sat_l(x,v,S)⟫

/-- The row function n↦n+1 is summable at dyadic weights.
A token (i,a,B) maps to the tagged subset {a,i}∪B. The tag
records whether a=i. The first one or two elements recover i,a. -/
theorem successor_dyadic_budget (hw : M.IsOmega w) {h : M.Domain}
    (fn : M.IsSetFunctionFromTo pairs h w w)
    (next : ∀ i r, Entry_d M i r h → M.SuccessorOf r i) :
    DyadicBudget_d pairs w h := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨one,oneSu,hOne⟩ := hw.1.2 o ho
  obtain_dep ⟨two,twoSu,hTwo⟩ := hw.1.2 one hOne
  have oOne := oneSu.predecessor_mem
  have oneTwo := twoSu.predecessor_mem
  have oTwo := (twoSu o).mpr (.inl oOne)
  have distinct : o ≠ one := fun eq => empty o (eq.symm ▸ oOne)
  refine ⟨fn,two,hTwo,?_⟩
  intro n hn
  obtain_dep ⟨X,mass⟩ := dyadic_mass_exists Z hw fn hn
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨H,prod⟩ := ZF.exists_cartesianProduct zf pairs two P
  let env := ((((Definable.nilEnv h).push h).push n).push o).push one
  let ψ : BinarySchema 4 := {code := closedₛ successorTokenCode_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have rel p x : ψ.denote env p x ↔ SuccessorTokenCode_d M h n o one p x := by
    simp only [ψ,schema_eval,successorTokenCode_sat_l M Z.1]
    rfl
  obtain_dep ⟨g,gf,code⟩ := ZFC.uniformize_formula_l pairs Z ψ env (X := X) (Y := H) (by
    intro p hp
    obtain_dep ⟨i,hi,r,a,B,q,ir,ar,bn,ij,aq,iq⟩ := (mass p).mp hp
    rcases (next i r ir a).mp ar with ai | eq
    · have an := ((hw.isOrdinal kp).mem hn).transitive i hi a ai
      obtainₛ S,read := ⟪j ∈ n | j = a ∨ j = i ∨ j ∈ B⟫
      have law j : M.mem j S ↔ j = a ∨ j = i ∨ M.mem j B := by
        refine (read j).trans ⟨And.right,?_⟩
        intro h
        exact ⟨h.elim (fun e => e.symm ▸ an) (fun e => e.elim
          (fun e => e.symm ▸ hi) (bn j)),h⟩
      obtain_dep ⟨x,key⟩ := pairs.total o S
      exact ⟨x,(prod x).mpr ⟨o,oTwo,S,(pow S).mpr (fun j hj => ((read j).mp hj).1),key⟩,
        (rel p x).mpr ⟨i,hi,r,a,B,q,o,S,ir,ar,bn,ij,aq,iq,.inr ⟨ai,rfl⟩,law,key⟩⟩
    · have eq' := Z.1.eq_of_same_members a i eq
      subst a
      obtainₛ S,read := ⟪j ∈ n | j = i ∨ j = i ∨ j ∈ B⟫
      have law j : M.mem j S ↔ j = i ∨ j = i ∨ M.mem j B := by
        refine (read j).trans ⟨And.right,?_⟩
        intro h
        exact ⟨h.elim (fun e => e.symm ▸ hi) (fun e => e.elim
          (fun e => e.symm ▸ hi) (bn j)),h⟩
      obtain_dep ⟨x,key⟩ := pairs.total one S
      exact ⟨x,(prod x).mpr ⟨one,oneTwo,S,(pow S).mpr (fun j hj => ((read j).mp hj).1),key⟩,
        (rel p x).mpr ⟨i,hi,r,i,B,q,one,S,ir,ar,bn,ij,aq,iq,.inl ⟨rfl,rfl⟩,law,key⟩⟩)
  refine ⟨X,P,H,mass,pow,prod,g,gf,?_⟩
  intro p p' x px px'
  obtain_dep ⟨i,hi,r,a,B,q,v,S,ir,ar,bn,ij,aq,iq,tag,law,key⟩ := (rel p x).mp (code p x px)
  obtain_dep ⟨i',hi',r',a',B',q',v',S',ir',ar',bn',ij',aq',iq',tag',law',key'⟩ := (rel p' x).mp (code p' x px')
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  have ai : a = i ∨ M.mem a i := tag.elim (fun t => .inl t.1) (fun t => .inr t.1)
  have ai' : a' = i' ∨ M.mem a' i' := tag'.elim (fun t => .inl t.1) (fun t => .inr t.1)
  have ord := (hw.isOrdinal kp).mem hn
  have an : M.mem a n := ai.elim (fun e => e.symm ▸ hi) (ord.transitive i hi a)
  have an' : M.mem a' n := ai'.elim (fun e => e.symm ▸ hi') (ord.transitive i' hi' a')
  have lower {a i B : M.Domain} (_an : M.mem a n) (_hi : M.mem i n)
      (ai : a = i ∨ M.mem a i) (ij : ∀ j, M.mem j B → M.mem i j)
      (bn : M.MemberSubset B n) (law : ∀ j, M.mem j S ↔ j = a ∨ j = i ∨ M.mem j B)
      (j) (hj : M.mem j S) : j = a ∨ M.mem a j := by
    rcases (law j).mp hj with e | e | h
    · exact .inl e
    · subst j
      exact ai.imp Eq.symm id
    · exact .inr (ai.elim (fun e => e.symm ▸ ij j h)
        (fun aI => (ord.mem (bn j h)).transitive i (ij j h) a aI))
  have ha := (law a).mpr (.inl rfl)
  have ha' := (law' a').mpr (.inl rfl)
  have ea : a = a' := by
    rcases lower an hi ai ij bn law a' ha' with eq | aa
    · exact eq.symm
    rcases lower an' hi' ai' ij' bn' law' a ha with eq | aa'
    · exact eq
    exact (KP.mem_irrefl_d kp a ((ord.mem an).transitive a' aa' a aa)).elim
  subst a'
  have ei : i = i' := by
    rcases tag with t | t
    · rcases tag' with t' | t'
      · exact t.1.symm.trans t'.1
      · exact (distinct (t'.2.symm.trans t.2)).elim
    · rcases tag' with t' | t'
      · exact (distinct (t.2.symm.trans t'.2)).elim
      have hiS := (law i).mpr (.inr (.inl rfl))
      have hiS' := (law' i').mpr (.inr (.inl rfl))
      rcases (law' i).mp hiS with eq | eq | iB
      · exact (KP.mem_irrefl_d kp a (eq ▸ t.1)).elim
      · exact eq
      rcases (law i').mp hiS' with eq | eq | iB'
      · exact (KP.mem_irrefl_d kp a (eq ▸ t'.1)).elim
      · exact eq.symm
      exact (KP.mem_irrefl_d kp i
        ((ord.mem hi).transitive i' (ij' i iB) i (ij i' iB'))).elim
  subst i'
  have eB : B = B' := Z.1.eq_of_same_members B B' (fun j => by
    constructor
    · intro hj
      rcases (law' j).mp ((law j).mpr (.inr (.inr hj))) with eq | eq | h
      · subst j
        exact (ai.elim (fun e => KP.mem_irrefl_d kp i (e ▸ ij a hj))
          (fun ai => KP.mem_irrefl_d kp a ((ord.mem an).transitive i (ij a hj) a ai))).elim
      · exact (KP.mem_irrefl_d kp i (eq ▸ ij j hj)).elim
      · exact h
    · intro hj
      rcases (law j).mp ((law' j).mpr (.inr (.inr hj))) with eq | eq | h
      · subst j
        exact (ai.elim (fun e => KP.mem_irrefl_d kp i (e ▸ ij' a hj))
          (fun ai => KP.mem_irrefl_d kp a ((ord.mem an).transitive i (ij' a hj) a ai))).elim
      · exact (KP.mem_irrefl_d kp i (eq ▸ ij' j hj)).elim
      · exact h)
  subst B'
  have eq := kpair_unique_l M Z.1 aq aq'
  subst q'
  exact kpair_unique_l M Z.1 iq iq'

theorem summable_laver_width_exists (hw : M.IsOmega w) :
    ∃ h, Narrow.Budget_d pairs w h ∧ DyadicBudget_d pairs w h ∧
      ∀ i r, Entry_d M i r h → M.SuccessorOf r i := by
  obtain_dep ⟨h,fn,next,bud⟩ := successor_width_exists Z hw
  exact ⟨h,bud,successor_dyadic_budget Z hw fn next,next⟩

#print axioms summable_laver_width_exists
#print axioms successor_laver_budget
#print axioms successor_width_exists
#print axioms successor_dyadic_budget
#print axioms image_finite_power
#print axioms image_dyadic_mass
#print axioms image_dyadic_budget
end Formalizations.MeetingMADNegativeGlobal
