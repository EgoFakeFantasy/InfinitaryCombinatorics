import YesMetaZFC.Model.Forcing.Iteration.Proper.Extension

/-! Turn an internal definition of three names into the successor formula
used by the YesMetaZFC recursion. A factor specifies its carrier, order
and top. It has no obligations about links, limit stages, or support. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable (hE : Extensional M) {n : Nat} (ψ : BinarySchema (n+4)) in
set_predicate Next_d / nextStage_m (ρ:assign[n] δ F G b D V) in M using hE, ψ :=
  ⟪∃ α B R A T t, Formula.satisfies_isSuccessor_iff(δ, α) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧
    binary_pred_sat_l(consₛ(A, consₛ(b, consₛ(R, consₛ(B, ρ)))), T, t) ∧
    row_next_sat_l(α, B, R, b, A, T, t, D, V)⟫

variable {n : Nat} (ψ : BinarySchema (n+4)) (ρ : Env M n)

/-- Bound parameters of ψ, followed by the earlier poset, its order,
its top, and the names of the new carrier, order, and top. -/
noncomputable def names (B R b A T t : M.Domain) : Prop :=
  ψ.denote (row_rule_env_l ρ B R b A) T t

noncomputable def successor : BinarySchema (n+4) := {
  code := closedₛ[by
    exact nextStage_m_freeClosed _ _ _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl rfl]
    nextStage_m ψ (fun i => .bound ⟨i.val+6, by omega⟩)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

include Z in
theorem successor_denote (δ F G b D V : M.Domain) :
    (successor ψ).denote (row_rule_env_l ρ δ F G b) D V ↔
      ∃ α B R A T t, M.SuccessorOf δ α ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
        names ψ ρ B R b A T t ∧ Row_next_d M α B R b A T t D V := by
  simp only [successor, schema_eval, nextStage_sat_l Z.1, Next_d, names]
  refine exists_congr fun α => exists_congr fun B => exists_congr fun R =>
    exists_congr fun A => exists_congr fun T => exists_congr fun t => ?_
  rw [← row_rule_env_cons_l ρ B R b A]
  rfl

/-- Only one-step facts are required. Uniqueness here concerns actual
name codes, not equality of their interpretations in one extension. -/
noncomputable def OrderedFactor : Prop :=
  ∀ α B R b, Row_stage_d M α B R b →
    ∃ A T t, names ψ ρ B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b ∧
      ∀ A' T' t', names ψ ρ B R b A' T' t' → A' = A ∧ T' = T ∧ t' = t

/-- In addition to the order, the predecessor forces properness. -/
noncomputable def ProperFactor : Prop :=
  ∀ α B R b, Row_stage_d M α B R b →
    ∃ A T t, names ψ ρ B R b A T t ∧ Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) b ∧
      Forces_d M B R B (proper_exists_m .newest (.bound 1)) (ord_env_l M A T) b ∧
      ∀ A' T' t', names ψ ρ B R b A' T' t' → A' = A ∧ T' = T ∧ t' = t

variable {ψ ρ}

/-- Use the upstream two-step construction and its uniqueness theorem,
including the links from every previous row. -/
theoremₛ order_rule_for (countable : Bool) {ω} (hw : M.IsOmega ω) (factor : OrderedFactor ψ ρ) :
    Row_rule_d pairs countable ω (successor ψ) ρ := by
  intro δ F G b sys supp succ
  obtain ⟨α, ha⟩ := succ
  obtain_dep ⟨B, hB⟩ := (sys.conditions.2.2 α).mp ha.predecessor_mem
  obtain_dep ⟨R, hR⟩ := (sys.relations.2.2 α).mp ha.predecessor_mem
  obtain_dep ⟨A, T, t, raw, na, nt, top, ord, greatest, uniq⟩ :=
    factor α B R b (sys.stages α B R hB hR)
  obtain_dep ⟨_, D, V, _, _, _, _, nextSys, step, _, _, cf, cg, support⟩ :=
    row_system_successor_l zf sys ha hB hR na nt top ord greatest
  have d := (cf δ D).mpr (Or.inr ⟨rfl, rfl⟩)
  have v := (cg δ V).mpr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨D, V, (successor_denote Z ψ ρ δ F G b D V).mpr
    ⟨α, B, R, A, T, t, ha, hB, hR, raw, step⟩,
    ⟨nextSys.stages δ D V d v, ?_, (support pairs countable ω hw supp) δ D d⟩, ?_⟩
  · intro i P S ip isr
    exact nextSys.links i δ P S D V ((cf i P).mpr (Or.inl ip)) ((cg i S).mpr (Or.inl isr))
      d v (sys.conditions.1.transitive.memberSubset ((sys.conditions.2.2 i).mpr ⟨P, ip⟩))
  · intro D' V' other
    obtain_dep ⟨α', B', R', A', T', t', ha', hb', hr', raw', step'⟩ :=
      (successor_denote Z ψ ρ δ F G b D' V').mp other
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 (sys.conditions.1.mem ha.predecessor_mem) ha ha'
    subst α'
    have eb := sys.conditions.2.1.2 α B B' hB hb'
    have er := sys.relations.2.1.2 α R R' hR hr'
    subst B' R'
    obtain ⟨rfl, rfl, rfl⟩ := uniq A' T' t' raw'
    exact row_next_unique_l M Z.1 step' step

theorem order_rule {ω} (hw : M.IsOmega ω) (factor : OrderedFactor ψ ρ) :
    Row_rule_d pairs true ω (successor ψ) ρ :=
  order_rule_for Z true hw factor

theorem rules {ω} (hw : M.IsOmega ω) (factor : ProperFactor ψ ρ) :
    Row_rule_d pairs true ω (successor ψ) ρ ∧ Row_pr_rule_d pairs (successor ψ) ρ := by
  constructor
  · apply order_rule Z hw
    intro α B R b stage
    obtain_dep ⟨A, T, t, raw, a, r, u, ord, top, _, uniq⟩ := factor α B R b stage
    exact ⟨A, T, t, raw, a, r, u, ord, top, uniq⟩
  · intro δ F G b D V sys _ output
    obtain_dep ⟨α, B, R, A, T, t, ha, hb, hr, raw, step⟩ :=
      (successor_denote Z ψ ρ δ F G b D V).mp output
    obtain_dep ⟨A', T', t', _, _, nt, _, _, _, pr, uniq⟩ :=
      factor α B R b (sys.stages α B R hb hr)
    obtain ⟨rfl, rfl, rfl⟩ := uniq A T t raw
    exact ⟨α, B, R, ha, hb, hr, _, _, _, nt, pr, step⟩

end InfinitaryCombinatorics.CountableSupport
