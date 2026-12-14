import Presentation
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! Internal Miller forcing on all finite sequences of naturals. Splitting
is required above each node, not necessarily at that node. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Miller
open YesMetaZFC.SetTheory.Descriptive

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MillerTree_d / millerTree_m (ω S P) in M using I :=
  ⟪tree_sat_l(S, P) ∧ (∃ o ∈ P, Formula.satisfies_isEmpty_iff(o)) ∧
    (∀ s ∈ P, ∃ t ∈ P, s ⊆ t ∧ (∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧
      (∃ u ∈ P, fseq_end_sat_l(ω, u, t, m))))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Poset_d / poset_m (ω A T S) in M using I :=
  ⟪fseq_space_sat_l(ω, ω, S) ∧
    (∀ p, p ∈ A ↔ MillerTree_d(ω, S, p)) ∧
    (∀ v ∈ T, ∃ p q, kpair_sat_l(v, p, q)) ∧
    (∀ p q, entry_sat_l(p, q, T) ↔ p ∈ A ∧ q ∈ A ∧ p ⊆ q)⟫

noncomputable def formula : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (poset_m .newest (.bound 2) (.bound 3) (.bound 1))) }

theorem formula_iff (η : Env M 3) :
    Formula.satisfies η formula.code.erase ↔
      ∃ ω, M.IsOmega ω ∧ Poset_d pairs ω (η.bound 1) (η.bound 2) (η.bound 0) := by
  simp only [formula, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, poset_sat_l pairs Z.1]
  rfl

theorem poset_exists {ω} (hw : M.IsOmega ω) : ∃ A T S, Poset_d pairs ω A T S := by
  obtain_dep ⟨S, space⟩ := ZF.fseq_space_exists_l pairs zf hw ω
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf S
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push S
  let φ : UnarySchema 2 := { code := closedₛ millerTree_m (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ MillerTree_d pairs ω S p :=
    readₛ millerTree_sat_l pairs Z.1 (ρ.push p) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A, carrier⟩ := ZF.separation_exists_d zf φ ρ P
  let ψ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have sub p q : ψ.denote (Definable.nilEnv ω) p q ↔ M.MemberSubset p q :=
    readₛ Formula.satisfies_subset_iff (((Definable.nilEnv ω).push p).push q) (.bound 1) .newest
  obtain_dep ⟨T, graph, edge⟩ := ZF.exists_setRelationOn_of_denote zf pairs ψ (Definable.nilEnv ω) A
  refine ⟨A, T, S, space, fun p => ?_, graph.1, fun p q =>
    (edge p q).trans (and_congr Iff.rfl (and_congr Iff.rfl (sub p q)))⟩
  exact (carrier p).trans ⟨fun h => (read p).mp h.2,
    fun h => ⟨(power p).mpr h.1.1, (read p).mpr h⟩⟩

theorem order_top {ω A T S} (hw : M.IsOmega ω) (h : Poset_d pairs ω A T S) :
    Preord_d M A T ∧ Top_d (M := M) A T S := by
  obtain_dep ⟨space, mem, _, edge⟩ := h
  have full : M.mem S A := by
    obtain_dep ⟨o, empty, ho⟩ := hw.1.1
    have root := (space o).mpr ⟨o, ho, ds_empty_fun_l pairs empty⟩
    refine (mem S).mpr ⟨⟨fun _ h => h, fun _ _ _ h _ => h⟩, ⟨o, root, empty⟩,
      fun s hs => ⟨s, hs, fun _ h => h, ?_⟩⟩
    intro n hn
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    obtain_dep ⟨k, hk, sk⟩ := (space s).mp hs
    obtain_dep ⟨l, u, hl, ul, endAt⟩ := ZF.fseq_end_exists_l pairs zf hw hk sk hm
    exact ⟨m, hm, succ.predecessor_mem, u, (space u).mpr ⟨l, hl, ul⟩, endAt⟩
  refine ⟨⟨fun p hp => (edge p p).mpr ⟨hp, hp, fun _ h => h⟩, ?_⟩, full,
    fun p hp => (edge p S).mpr ⟨hp, full, ((mem p).mp hp).1.1⟩⟩
  intro p q r hp _ hr pq qr
  exact (edge p r).mpr ⟨hp, hr, fun s hs =>
    ((edge q r).mp qr).2.2 s (((edge p q).mp pq).2.2 s hs)⟩

theorem unique {ω A T S A' T' S'} (h : Poset_d pairs ω A T S) (h' : Poset_d pairs ω A' T' S') :
    T = T' ∧ A = A' ∧ S = S' := by
  obtain_dep ⟨space, ha, graph, edge⟩ := h
  obtain_dep ⟨space', ha', graph', edge'⟩ := h'
  have es := Z.1.eq_of_same_members S S' (fun i => (space i).trans (space' i).symm)
  subst S'
  have eq := Z.1.eq_of_same_members A A' (fun p => (ha p).trans (ha' p).symm)
  subst A'
  exact ⟨entry_ext_l M Z.1 graph graph' (fun p q => (edge p q).trans (edge' p q).symm), rfl, rfl⟩

theorem description : Definable.Description.{u} formula := by
  constructor
  · intro N C η
    obtain ⟨ω, hw⟩ := ZF.exists_omega (ZFC.models_zf_l C)
    obtain_dep ⟨A, T, S, poset⟩ := poset_exists C hw
    exact ⟨T, A, S, (formula_iff C _).mpr ⟨ω, hw, poset⟩⟩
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
theorem canonical_names {B R} (O : Cond_order_d M B R B) (b : M.Domain) :
    ∃ A T t, names (Definable.nameSchema formula) (Definable.nilEnv b) B R b A T t ∧
      ∀ A' T' t', names (Definable.nameSchema formula) (Definable.nilEnv b) B R b A' T' t' →
        A' = A ∧ T' = T ∧ t' = t :=
  Definable.canonical Z formula description.defines (Definable.nilEnv b) O b

end Miller

end InfinitaryCombinatorics.CountableSupport
