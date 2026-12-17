import FiniteDensity

/-! One next-stage slalom captures the whole internal family, even when
its members have different names and the list itself is new. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Localization

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CapturesSmall_d / capturesSmall_m (w c) in M using I :=
  ⟪∀ μ ∈ c, ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,μ) →
    (∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) →
    ∃ s, Stem.slalom_sat_l(w,s,w) ∧ ∀ f ∈ X, ∃ n ∈ w,
      ∀ i ∈ w, n ∈ i → ∀ a x, entry_sat_l(i,a,s) → entry_sat_l(i,x,f) → x ∈ a⟫

variable {ω κ γ P b δ F K D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema formula))
  (Definable.nilEnv ω) δ F K

theoremₛ captures {cf} (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ)) :
    CapturesSmall_d (pairing ez) (e ω) ν := by
  have st := it.1.stages γ D V hd hv
  have proper := ccc_proper_l st.order Z hw (Definable.chain Z _ chain hw it γ D V hd hv)
  obtainₛ W, prod := ⟪ω × ω⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨_,j,cj,_,_,_,read⟩ :=
    read_with_cover Z hw count it.1 (finite_domains Z hw it.2.1) proper
      (bounded_limit_of_large Z hc large) hd hv gen
  have same : j = e := by
    funext x
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base x
    exact qval_unique_l (cj x s cs) (chk x s cs)
  subst j
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  intro μ lt X size family
  obtain_dep ⟨α,B,R,ha,hb,hr,j,h,old⟩ :=
    common_prefix Z it.1 lim.1 hd hv gen ez e chk full inj (W := W) (by
      intro x hx
      obtain_dep ⟨a,T,L,r,ag,at',al,_,nr,val⟩ := read x hx
      exact ⟨a,T,L,r,ag,at',al,nr,val⟩) cof lt size
      (fun x hx => graph_sub ez square (family x hx))
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after_for Z hw ordered it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (Stem.formula_iff h.zfc Stem.locStemTest Stem.catchTest η).mp sat
  have eq := PrefixMap.same_omega Z h st.order gen wn nat
  obtain_dep ⟨s,sl,all⟩ := slalom h.zfc ez wn pos j h.injective h.full sub g
  rw [← eq] at family ⊢
  refine ⟨s,sl,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := old x hx
  exact all y (reflect_graph h.zfc ez j h.injective h.full (family _ hx))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Terminal_d / terminal_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.unbLeast_sat_l(w,c) ∧
    Values.domLeast_sat_l(w,c) ∧ capturesSmall_sat_l(w,c)⟫

noncomputable def terminal : Sentence := ⟨terminal_m,terminal_m_freeClosed⟩

theoremₛ terminal_generic (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (η : Env (later) 0) : Formula.satisfies η terminal_m := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z ground.1 ground.2.1 ground.2.2.1
  have wg := ground.2.2.1.1.transitive κ kg ω wk
  obtain_dep ⟨ez,e,chk,full,inj,nat,both⟩ := exact_values Z ground.1 it reg wg hd hv gen
  obtain ⟨first,second,regular⟩ :=
    Values.checked_successors Z chain ground.1 ground.2.1 ground.2.2.1 it hd hv gen ez e chk full inj nat
  obtain ⟨ub,dom⟩ := both _ regular
  obtain_dep ⟨Q,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e ω)
  have size := finite_continuum Z chain realSized enum onto ground it hd hv gen ez e chk full inj nat py dom
  exact (terminal_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,⟨nat,first,second,py,size⟩,
    ub,dom,captures Z ground.1 it reg wg hd hv gen ez e chk full inj nat regular⟩

end Localization
end InfinitaryCombinatorics.CountableSupport
