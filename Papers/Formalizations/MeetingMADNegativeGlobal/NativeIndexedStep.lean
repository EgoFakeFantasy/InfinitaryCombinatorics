import Formalizations.MeetingMADNegativeGlobal.NativeVaryingDensity

/-! A history-aware named factor schema. The current stage and the literal
entire earlier row system are parameters of the factor selection; they are
not inferred from a raw condition set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace IndexedFactor

variable (hE : Extensional M) {n : Nat} (ψ : BinarySchema (n+7)) in
set_predicate Next_d / next_m (ρ:assign[n] β F K b D V) in M using hE, ψ :=
  ⟪∃ α B R A T t, Formula.satisfies_isSuccessor_iff(β, α) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, K) ∧
    binary_pred_sat_l(consₛ(A, consₛ(b, consₛ(R, consₛ(B, consₛ(K, consₛ(F, consₛ(β, ρ))))))), T, t) ∧
    row_next_sat_l(α, B, R, b, A, T, t, D, V)⟫

variable {n : Nat} (ψ : BinarySchema (n+7)) (ρ : Env M n)

/-- The factor selector is allowed to read the actual prefix history. -/
noncomputable def names (β F K B R b A T t : M.Domain) : Prop :=
  ψ.denote ⟨Surface.sp_cons A (Surface.sp_cons b (Surface.sp_cons R (Surface.sp_cons B
    (Surface.sp_cons K (Surface.sp_cons F (Surface.sp_cons β ρ.bound)))))), ρ.free⟩ T t

noncomputable def successor : BinarySchema (n+4) := {
  code := closedₛ[by exact next_m_freeClosed _ _ _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl rfl]
    next_m ψ (fun i => .bound ⟨i.val+6, by omega⟩)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

include Z in
theorem successor_denote (β F K b D V : M.Domain) :
    (successor ψ).denote (row_rule_env_l ρ β F K b) D V ↔
      ∃ α B R A T t, M.SuccessorOf β α ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
        names ψ ρ β F K B R b A T t ∧ Row_next_d M α B R b A T t D V := by
  simp only [successor, schema_eval, next_sat_l Z.1, Next_d, names]
  refine exists_congr fun α => exists_congr fun B => exists_congr fun R =>
    exists_congr fun A => exists_congr fun T => exists_congr fun t => ?_
  rfl

/-- Only one-step selection, relative to a genuine earlier row system.
The local input may depend on the complete F,K history and stage β.
No limit-stage rule or fact is assumed. -/
noncomputable def Ordered (ψ : BinarySchema (n+7)) (ρ : Env M n) : Prop :=
  ∀ β F K b (_sys : Row_system_d pairs β F K b) α B R,
    M.SuccessorOf β α → Entry_d M α B F → Entry_d M α R K →
    ∃ A T t, names ψ ρ β F K B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b ∧
      ∀ A' T' t', names ψ ρ β F K B R b A' T' t' → A' = A ∧ T' = T ∧ t' = t

noncomputable def Proper (ψ : BinarySchema (n+7)) (ρ : Env M n) : Prop :=
  ∀ β F K b (_sys : Row_system_d pairs β F K b) α B R,
    M.SuccessorOf β α → Entry_d M α B F → Entry_d M α R K →
    ∃ A T t, names ψ ρ β F K B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b ∧
      Forces_d M B R B (proper_exists_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      ∀ A' T' t', names ψ ρ β F K B R b A' T' t' → A' = A ∧ T' = T ∧ t' = t

variable {ψ ρ}
theorem ordered (factor : Proper Z ψ ρ) : Ordered Z ψ ρ := by
  intro β F K b sys α B R succ hb hr
  obtain_dep ⟨A,T,t,raw,na,nt,nu,pre,top,_,unique⟩ := factor β F K b sys α B R succ hb hr
  exact ⟨A,T,t,raw,na,nt,nu,pre,top,unique⟩

theorem order_rule_for (countable : Bool) {ω} (hw : M.IsOmega ω)
    (factor : Ordered Z ψ ρ) : Row_rule_d pairs countable ω (successor ψ) ρ := by
  intro β F G b sys supp succ
  obtain ⟨α,ha⟩ := succ
  obtain_dep ⟨B,hB⟩ := (sys.conditions.2.2 α).mp ha.predecessor_mem
  obtain_dep ⟨R,hR⟩ := (sys.relations.2.2 α).mp ha.predecessor_mem
  obtain_dep ⟨A,T,t,raw,na,nt,top,ord,greatest,uniq⟩ :=
    factor β F G b sys α B R ha hB hR
  obtain_dep ⟨_,D,V,_,_,_,_,nextSys,step,_,_,cf,cg,support⟩ :=
    row_system_successor_l zf sys ha hB hR na nt top ord greatest
  have d := (cf β D).mpr (Or.inr ⟨rfl,rfl⟩)
  have v := (cg β V).mpr (Or.inr ⟨rfl,rfl⟩)
  refine ⟨D,V,(successor_denote Z ψ ρ β F G b D V).mpr
    ⟨α,B,R,A,T,t,ha,hB,hR,raw,step⟩,
    ⟨nextSys.stages β D V d v,?_,(support pairs countable ω hw supp) β D d⟩,?_⟩
  · intro i P S ip isr
    exact nextSys.links i β P S D V ((cf i P).mpr (Or.inl ip)) ((cg i S).mpr (Or.inl isr))
      d v (sys.conditions.1.transitive.memberSubset ((sys.conditions.2.2 i).mpr ⟨P,ip⟩))
  · intro D' V' other
    obtain_dep ⟨α',B',R',A',T',t',ha',hb',hr',raw',step'⟩ :=
      (successor_denote Z ψ ρ β F G b D' V').mp other
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 (sys.conditions.1.mem ha.predecessor_mem) ha ha'
    subst α'
    have eb := sys.conditions.2.1.2 α B B' hB hb'
    have er := sys.relations.2.1.2 α R R' hR hr'
    subst B' R'
    obtain ⟨rfl,rfl,rfl⟩ := uniq A' T' t' raw'
    exact row_next_unique_l M Z.1 step' step

theorem rules {ω} (hw : M.IsOmega ω) (factor : Proper Z ψ ρ) :
    Row_rule_d pairs true ω (successor ψ) ρ ∧ Row_pr_rule_d pairs (successor ψ) ρ := by
  constructor
  · exact order_rule_for Z true hw (ordered Z factor)
  · intro β F G b D V sys _ output
    obtain_dep ⟨α,B,R,A,T,t,ha,hb,hr,raw,step⟩ :=
      (successor_denote Z ψ ρ β F G b D V).mp output
    obtain_dep ⟨A',T',t',_,_,nt,_,_,_,pr,uniq⟩ := factor β F G b sys α B R ha hb hr
    obtain ⟨rfl,rfl,rfl⟩ := uniq A T t raw
    exact ⟨α,B,R,ha,hb,hr,_,_,_,nt,pr,step⟩


variable {ω δ b F K α β B R D V : M.Domain}

/-- Identify the **literal** earlier history used in the actual row recursion
and the actual factor names selected from it. -/
theorem decode_row {countable : Bool} (hw : M.IsOmega ω) (factor : Ordered Z ψ ρ)
    (it : Row_iteration_d pairs countable ω b (successor ψ) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hc : Entry_d M β D F) (hs : Entry_d M β V K) :
    ∃ (F' K' : M.Domain) (sys : Row_system_d pairs β F' K' b),
      Entry_d M α B F' ∧ Entry_d M α R K' ∧
      ∃ A T t, Row_next_d M α B R b A T t D V ∧
        names ψ ρ β F' K' B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
        Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
        Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b := by
  obtain_dep ⟨F',K',hf,hk,part,action⟩ :=
    row_iteration_step_l zf hw (order_rule_for Z countable hw factor) it hc hs
  have ord := part.1.conditions.1.mem succ.predecessor_mem
  rcases action with ⟨_,next⟩ | lim
  · rw [row_rule_env_cons_l ρ β F' K' b] at next
    obtain_dep ⟨a,P,L,A,T,t,ha,hp,hl,raw,step⟩ :=
      (successor_denote Z ψ ρ β F' K' b D V).mp next
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 ord succ ha
    subst a
    have ep := it.1.conditions.2.1.2 α P B ((hf.2 α P).mp hp).2 hb
    have el := it.1.relations.2.1.2 α L R ((hk.2 α L).mp hl).2 hr
    subst P L
    obtain_dep ⟨A',T',t',_,na,nt,nu,pre,top,unique⟩ :=
      factor β F' K' b part.1 α B R succ hp hl
    obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
    exact ⟨F',K',part.1,hp,hl,A,T,t,step,raw,na,nt,nu,pre,top⟩
  · exact (successor_not_union_l ord succ lim.sup).elim

#print axioms successor_denote
#print axioms order_rule_for
#print axioms rules
#print axioms decode_row
end IndexedFactor
end InfinitaryCombinatorics.CountableSupport
