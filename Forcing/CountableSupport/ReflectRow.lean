import DensePrefixes
import YesMetaZFC.SetTheory.Pmax.Prep.LevyChainCond

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Pmax.Prep

variable (M : Structure.{u}) in
set_predicate WitnessRow_d / witnessRow_m (F D V A q β) in M :=
  ⟪(∃ a ∈ A, cmp_sat_l(D, V, D, q, a)) →
    ∃ P, entry_sat_l(β, P, F) ∧ ∃ a ∈ A, a ∈ P ∧ cmp_sat_l(D, V, D, q, a)⟫

variable (M : Structure.{u}) in
set_predicate Reflect_d / reflect_m (F K D V A α β) in M :=
  ⟪∃ B R E, entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, K) ∧
    (∀ p ∈ B, ∃ q ∈ E, below_sat_l(B, R, B, q, p)) ∧
    (∀ q ∈ E, witnessRow_sat_l(F, D, V, A, q, β))⟫

variable {ω δ γ F K D V b κ A : M.Domain}

/-- Every condition has bounded support at a limit where every countable
subset is bounded. This also works without a chosen cofinal sequence. -/
theorem row_early (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F)
    (ord : M.IsOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (bounded : ∀ X, M.MemberSubset X γ → M.CardinalLessOrEqual pairs X ω →
      ∃ α, M.mem α γ ∧ M.MemberSubset X α)
    {p} (hp : M.mem p D) : ∃ α B, M.mem α γ ∧ Entry_d M α B F ∧ M.mem p B := by
  obtain_dep ⟨X, dom, size⟩ := supp γ D hd p hp
  have row := (sys.stages γ D V hd hv).rows p hp
  obtain_dep ⟨α, ha, sub⟩ := bounded X (fun i hi =>
    ((dom i).mp hi).elim fun x ix => row.domain i x ix) size
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd ha
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  obtain_dep ⟨q, hq, rest⟩ := link.restrict p hp
  have self : M.IsRestrictionOf pairs p p α := ⟨row.graph, fun i x =>
    ⟨fun h => ⟨sub i ((dom i).mpr ⟨x, h⟩), h⟩, And.right⟩⟩
  exact ⟨α, B, ha, hb, rest.eq Z.1 self ▸ hq⟩

theorem regular_cut (reg : M.IsRegularCardinal pairs γ)
    {μ X} (lt : M.mem μ γ) (sub : M.MemberSubset X γ)
    (size : M.CardinalLessOrEqual pairs X μ) : ∃ β, M.mem β γ ∧ M.MemberSubset X β := by
  obtain_dep ⟨a, ha, bound⟩ := (ZF.small_subset_bounded_l pairs zf reg sub lt size).exists_bound
  obtain_dep ⟨β, hb, ab⟩ := reg.isLimitOrdinal.2.2 a ha
  exact ⟨β, hb, fun i hi => (bound i hi).elim (fun eq => eq.symm ▸ ab)
    (fun ia => (reg.isLimitOrdinal.1.mem hb).transitive a ab i ia)⟩

/-- For each earlier row choose a bound on antichain witnesses for all
conditions in one dense subset. Only this ordinal has to be recorded. -/
theorem reflect_row (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F)
    (reg : M.IsRegularCardinal pairs γ) (hwγ : M.mem ω γ)
    (lt : M.mem κ γ) (den : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (anti : Antichain_d M D V D A) {α} (ha : M.mem α γ) :
    ∃ β, M.mem β γ ∧ Reflect_d M F K D V A α β := by
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd ha
  obtain_dep ⟨E, _, size, dense⟩ := den α B R ha hb hr
  let ρ := ((((Definable.nilEnv F).push F).push D).push V).push A
  let φ : BinarySchema 4 := {
    code := closedₛ witnessRow_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q i : φ.denote ρ q i ↔ WitnessRow_d M F D V A q i :=
    readₛ witnessRow_sat_l M Z.1 ((ρ.push q).push i) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ord := reg.isLimitOrdinal.1
  obtain_dep ⟨J, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := E) (Y := γ) (by
    intro q _
    by_cases hit : ∃ a, M.mem a A ∧ Cmp_d M D V D q a
    · obtain_dep ⟨a, aa, cmp⟩ := hit
      obtain_dep ⟨i, P, hi, ip, ap⟩ := row_early Z sys supp ord hd hv
        (fun _ => regular_cut Z reg hwγ) (anti.1 a aa).1
      exact ⟨i, hi, (read q i).mpr (fun _ => ⟨P, ip, a, aa, ap, cmp⟩)⟩
    exact ⟨α, ha, (read q α).mpr (fun h => (hit h).elim)⟩)
  obtain_dep ⟨X, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset X γ := fun i hi =>
    ((range i).mp hi).elim fun _ qi => fn.output_mem_of_pairMember qi
  obtain_dep ⟨β, hβ, cut⟩ := regular_cut Z reg lt sub
    (small_range Z (ord.mem lt) size fn.1 fn.2.1 range)
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd hβ
  refine ⟨β, hβ, B, R, E, hb, hr, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨q, qp, qe⟩ := dense p hp
    exact ⟨q, qe, qp⟩
  intro q qe hit
  obtain_dep ⟨i, hi, qi⟩ := fn.2.2 q qe
  obtain_dep ⟨P, ip, a, aa, ap, cmp⟩ := (read q i).mp (law q i qi) hit
  obtain_dep ⟨T, it⟩ := (sys.relations.2.2 i).mp ((sys.conditions.2.2 i).mpr ⟨P, ip⟩)
  have link := sys.links i β P T C S ip it hc hs
    ((ord.mem hβ).transitive.memberSubset (cut i ((range i).mpr ⟨q, qi⟩)))
  exact ⟨C, hc, a, aa, link.mem _ ap, cmp⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Tall_d / tall_m (ω a) in M using I :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(a) ∧ (∀ g, Formula.satisfies_isFunctionFromTo_iff(g, ω, a) →
    ∃ β ∈ a, ∀ n y, entry_sat_l(n, y, g) → y ∈ β)⟫

/-- A countable subset is covered by one sequence, with an arbitrary
default value for unused indices. -/
theorem Tall_d.bound {a} (h : Tall_d pairs ω a)
    (X : M.Domain) (sub : M.MemberSubset X a) (small : M.CardinalLessOrEqual pairs X ω) :
    ∃ β, M.mem β a ∧ M.MemberSubset X β := by
  obtain_dep ⟨J, inj⟩ := small
  let ρ := (Definable.nilEnv J).push J
  let φ : BinarySchema 1 := {
    code := closedₛ .forallE (.imp (entry_m .newest (.bound 2) (.bound 3))
      (Formula.extensionalEq .newest (.bound 1))) }
  have read i x : φ.denote ρ i x ↔ ∀ y, Entry_d M y i J → y = x := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      entry_sat_l M Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := a) (by
    intro i _
    by_cases ex : ∃ y, Entry_d M y i J
    · obtain_dep ⟨y, yi⟩ := ex
      exact ⟨y, sub y (inj.1.input_mem_of_pairMember yi),
        (read i y).mpr (fun z zi => inj.2 z y i zi yi)⟩
    obtain_dep ⟨y, hy⟩ := h.1.2.1
    exact ⟨y, hy, (read i y).mpr (fun z zi => (ex ⟨z, zi⟩).elim)⟩)
  obtain_dep ⟨β, hb, all⟩ := h.2 g fn
  refine ⟨β, hb, ?_⟩
  intro x hx
  obtain_dep ⟨i, hi, xi⟩ := inj.1.2.2 x hx
  obtain_dep ⟨y, _, iy⟩ := fn.2.2 i hi
  exact ((read i y).mp (law i y iy) x xi).symm ▸ all i y iy

/-- Close under a definable choice of witnesses on all earlier rows
at a point of uncountable cofinality. Applies both in the ground and
inside an extension, using its own stationary-set theorem. -/
theorem reflecting_schema (hw : M.IsOmega ω) (hωκ : M.mem ω κ)
    (reg : M.IsRegularCardinal pairs γ) (regκ : M.IsRegularCardinal pairs κ)
    (lt : M.mem κ γ) {W} (cw : Oc_club_d γ W) {n} (φ : BinarySchema n) (ρ : Env M n)
    (P : M.Domain → M.Domain → Prop)
    (rel : ∀ i j, φ.denote ρ i j ↔ P i j)
    (next : ∀ α, M.mem α γ → ∃ β, M.mem β γ ∧ P α β) :
    ∃ a, M.mem a W ∧ M.mem a γ ∧ Tall_d pairs ω a ∧
      ∀ α, M.mem α a → ∃ β, M.mem β a ∧ P α β := by
  obtain_dep ⟨g, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := γ) (by
    intro i hi
    obtain_dep ⟨j, hj, h⟩ := next i hi
    exact ⟨j, hj, (rel i j).mpr h⟩)
  have hωγ := reg.1.1.transitive κ lt ω hωκ
  obtain_dep ⟨C, club, closed⟩ := oc_fn_club_l pairs zf hw hωγ reg (fn0_of_function_l kp fn)
  let η := (Definable.nilEnv ω).push ω
  let ψ : UnarySchema 1 := { code := closedₛ tall_m (.bound 1) .newest }
  obtain_dep ⟨S, spec⟩ := ZF.separation_exists_d zf ψ η γ
  have hs a : M.mem a S ↔ M.mem a γ ∧ Tall_d pairs ω a :=
    (spec a).trans (and_congr Iff.rfl (readₛ tall_sat_l pairs Z.1 (η.push a) (.bound 1) .newest))
  have stat := oc_cof_gt_omega_stationary_l Z hw hωγ reg regκ hωκ lt hs
  obtain_dep ⟨J, cj, specJ⟩ := oc_inter_club_l pairs zf hw hωγ reg cw club
  obtain_dep ⟨a, sa, ja⟩ := stat.2 J cj
  obtain ⟨wa,ca⟩ := (specJ a).mp ja
  obtain ⟨ha, tall⟩ := (hs a).mp sa
  refine ⟨a, wa, ha, tall, ?_⟩
  intro i hi
  obtain_dep ⟨j, _, ij⟩ := fn.2.2 i (reg.1.1.transitive a ha i hi)
  exact ⟨j, ((closed a).mp ca).2.2 i j hi ij, (rel i j).mp (law i j ij)⟩

/-- Close under the bound from each smaller row, at a point where
countable support is bounded. The stationary-set theorem is upstream. -/
theorem reflecting_cut (hw : M.IsOmega ω) (hωκ : M.mem ω κ)
    (reg : M.IsRegularCardinal pairs γ) (regκ : M.IsRegularCardinal pairs κ)
    (lt : M.mem κ γ)
    (next : ∀ α, M.mem α γ → ∃ β, M.mem β γ ∧ Reflect_d M F K D V A α β) :
    ∃ a, M.mem a γ ∧ Tall_d pairs ω a ∧
      ∀ α, M.mem α a → ∃ β, M.mem β a ∧ Reflect_d M F K D V A α β := by
  let ρ := (((((Definable.nilEnv F).push F).push K).push D).push V).push A
  let φ : BinarySchema 5 := {
    code := closedₛ reflect_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i j : φ.denote ρ i j ↔ Reflect_d M F K D V A i j :=
    readₛ reflect_sat_l M Z.1 ((ρ.push i).push j) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,_,ok⟩ := reflecting_schema Z hw hωκ reg regκ lt
    (oc_self_club_l reg.isLimitOrdinal) φ ρ _ rel next
  exact ⟨a,ok⟩

end InfinitaryCombinatorics.CountableSupport
