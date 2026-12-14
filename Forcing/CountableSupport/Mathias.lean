import Presentation

/-! Internal classical Mathias forcing. The reservoir ranges over all
unbounded subsets of the model's omega. Stems are internally finite. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Mathias

variable (I : kpair_convention_l.Interpretation M) in
set_predicate StemPool_d / stemPool_m (ω s a) in M using I :=
  ⟪s ⊆ ω ∧ a ⊆ ω ∧ finite_sat_l(ω, s) ∧ (∀ n ∈ ω, ∃ m ∈ a, n ∈ m) ∧
    (∀ i ∈ s, ∀ j ∈ a, i ∈ j)⟫

variable (M : Structure.{u}) in
set_predicate Stronger_d / stronger_m (p q) in M :=
  ⟪∃ s a r c, kpair_sat_l(p, s, a) ∧ kpair_sat_l(q, r, c) ∧
    r ⊆ s ∧ a ⊆ c ∧ (∀ n ∈ s, n ∈ r ∨ n ∈ c)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Poset_d / poset_m (ω A T t) in M using I :=
  ⟪(∀ p, p ∈ A ↔ (∃ s a, kpair_sat_l(p, s, a) ∧ StemPool_d(ω, s, a))) ∧
    (∀ v ∈ T, ∃ p q, kpair_sat_l(v, p, q)) ∧
    (∀ p q, entry_sat_l(p, q, T) ↔ p ∈ A ∧ q ∈ A ∧ stronger_sat_l(p, q)) ∧
    (∃ o, Formula.satisfies_isEmpty_iff(o) ∧ kpair_sat_l(t, o, ω))⟫

noncomputable def formula : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (poset_m .newest (.bound 2) (.bound 3) (.bound 1))) }

theorem formula_iff (η : Env M 3) :
    Formula.satisfies η formula.code.erase ↔
      ∃ ω, M.IsOmega ω ∧ Poset_d pairs ω (η.bound 1) (η.bound 2) (η.bound 0) := by
  simp only [formula, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, poset_sat_l pairs Z.1]
  rfl

/-- Separate pairs of subsets of ω, then form the extension relation on
the resulting carrier. Neither component uses external naturals. -/
theorem poset_exists (ω : M.Domain) : ∃ A T t, Poset_d pairs ω A T t := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf ω
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : BinarySchema 1 := { code := closedₛ stemPool_m (.bound 2) (.bound 1) .newest }
  have read s a : φ.denote ρ s a ↔ StemPool_d pairs ω s a :=
    readₛ stemPool_sat_l pairs Z.1 ((ρ.push s).push a) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A, ha, _⟩ := name_rows_l M (ZF.modelsKP zf) (ZF.separates_l zf) φ ρ P P
  let ψ : BinarySchema 0 := { code := closedₛ stronger_m (.bound 1) .newest }
  have rel p q : ψ.denote (Definable.nilEnv ω) p q ↔ Stronger_d M p q :=
    readₛ stronger_sat_l M Z.1 (((Definable.nilEnv ω).push p).push q) (.bound 1) .newest
  obtain_dep ⟨T, graph, edge⟩ := ZF.exists_setRelationOn_of_denote zf pairs ψ (Definable.nilEnv ω) A
  obtain_dep ⟨o, empty⟩ := KP.exists_empty (ZF.modelsKP zf)
  obtain_dep ⟨t, ht⟩ := (pairs).total o ω
  refine ⟨A, T, t, fun p => ?_, graph.1, fun p q => ?_, o, empty, ht⟩
  · constructor
    · intro hp
      obtain_dep ⟨s, a, _, _, hp', h⟩ := (ha p).mp hp
      exact ⟨s, a, hp', (read s a).mp h⟩
    · rintro ⟨s, a, hp, h⟩
      exact (ha p).mpr ⟨s, a, (power s).mpr h.1, (power a).mpr h.2.1, hp, (read s a).mpr h⟩
  · exact (edge p q).trans (and_congr Iff.rfl (and_congr Iff.rfl (rel p q)))

theorem order_top {ω A T t} (hw : M.IsOmega ω) (h : Poset_d pairs ω A T t) :
    Preord_d M A T ∧ Top_d (M := M) A T t := by
  obtain_dep ⟨mem, _, edge, o, empty, ht⟩ := h
  have base : M.mem t A := by
    refine (mem t).mpr ⟨o, ω, ht, fun i hi => (empty i hi).elim, fun _ h => h,
      ZF.finite_empty_l pairs zf hw empty, ?_, fun i hi => (empty i hi).elim⟩
    intro n hn
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    exact ⟨m, hm, succ.predecessor_mem⟩
  refine ⟨⟨?_, ?_⟩, base, ?_⟩
  · intro p hp
    obtain_dep ⟨s, a, pair, _⟩ := (mem p).mp hp
    exact (edge p p).mpr ⟨hp, hp, s, a, s, a, pair, pair, fun _ h => h, fun _ h => h,
      fun _ h => Or.inl h⟩
  · intro p q r hp _ hr pq qr
    obtain_dep ⟨_, _, s, a, u, c, ps, qu, us, ac, su⟩ := (edge p q).mp pq
    obtain_dep ⟨_, _, u', c', v, d, qu', rv, vu, cd, uv⟩ := (edge q r).mp qr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M qu qu'
    exact (edge p r).mpr ⟨hp, hr, s, a, v, d, ps, rv,
      fun i hi => us i (vu i hi), fun i hi => cd i (ac i hi),
      fun i hi => (su i hi).elim (uv i) (fun hc => Or.inr (cd i hc))⟩
  · intro p hp
    obtain_dep ⟨s, a, ps, cond⟩ := (mem p).mp hp
    exact (edge p t).mpr ⟨hp, base, s, a, o, ω, ps, ht, fun i hi => (empty i hi).elim,
      cond.2.1, fun i hi => Or.inr (cond.1 i hi)⟩

theorem unique {ω A T t A' T' t'} (h : Poset_d pairs ω A T t) (h' : Poset_d pairs ω A' T' t') :
    T = T' ∧ A = A' ∧ t = t' := by
  obtain_dep ⟨ha, graph, edge, o, empty, top⟩ := h
  obtain_dep ⟨ha', graph', edge', o', empty', top'⟩ := h'
  have ao := Z.1.eq_of_same_members o o' (fun i => iff_of_false (empty i) (empty' i))
  subst o'
  have eq := Z.1.eq_of_same_members A A' (fun p => (ha p).trans (ha' p).symm)
  subst A'
  exact ⟨entry_ext_l M Z.1 graph graph' (fun p q => (edge p q).trans (edge' p q).symm),
    rfl, kpair_unique_l M Z.1 top top'⟩

theorem description : Definable.Description.{u} formula := by
  constructor
  · intro N C η
    obtain ⟨ω, hw⟩ := ZF.exists_omega (ZFC.models_zf_l C)
    obtain_dep ⟨A, T, t, poset⟩ := poset_exists C ω
    exact ⟨T, A, t, (formula_iff C _).mpr ⟨ω, hw, poset⟩⟩
  · intro N C η η' h h'
    obtain_dep ⟨ω, hw, poset⟩ := (formula_iff C η).mp h
    obtain_dep ⟨ω', hw', poset'⟩ := (formula_iff C η').mp h'
    have eq := C.1.eq_of_same_members ω ω' (fun i => ⟨hw.2 ω' hw'.1 i, hw'.2 ω hw.1 i⟩)
    subst ω'
    exact unique C poset poset'

theorem ordered : Definable.Ordered.{u} formula := by
  refine ⟨description.defines, ?_⟩
  intro N C η h
  obtain_dep ⟨ω, hw, poset⟩ := (formula_iff C η).mp h
  exact order_top C hw poset

/-- Construct the actual countable-support iteration through every
internal ordinal γ, including zero and limits of countable cofinality. -/
theorem iteration {ω γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
        (Definable.nilEnv ω) δ F G ∧ Entry_d M γ D F ∧ Entry_d M γ V G :=
  Definable.build Z formula ordered hw ord

include Z in
/-- The entire Mathias poset of the next extension, not a check-name
of the ground reservoirs. This does not yet assert properness. -/
theorem canonical_names {B R} (O : Cond_order_d M B R B) (b : M.Domain) :
    ∃ A T t, names (Definable.nameSchema formula) (Definable.nilEnv b) B R b A T t ∧
      ∀ A' T' t', names (Definable.nameSchema formula) (Definable.nilEnv b) B R b A' T' t' →
        A' = A ∧ T' = T ∧ t' = t :=
  Definable.canonical Z formula description.defines (Definable.nilEnv b) O b

end Mathias

end InfinitaryCombinatorics.CountableSupport
