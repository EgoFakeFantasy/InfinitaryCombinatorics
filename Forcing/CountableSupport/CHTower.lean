import CountableTower

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

variable (M : Structure.{u}) in
set_predicate MeetsReal_d / meetsReal_m (ω E F i X) in M :=
  ⟪infiniteReal_sat_l(ω, X) ∧ (∀ Y, entry_sat_l(i, Y, E) → monoSet_sat_l(Y, X)) ∧
    ∀ j ∈ i, ∀ Y, entry_sat_l(j, Y, F) → tailSub_sat_l(ω, X, Y)⟫

variable (M : Structure.{u}) in
set_predicate TowerAt_d / towerAt_m (ω E F i) in M :=
  ⟪∀ X, entry_sat_l(i, X, F) → meetsReal_sat_l(ω, E, F, i, X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Request_d / request_m (ω κ E H X) in M using I :=
  ⟪∀ i ∈ κ, Formula.satisfies_isDomain_iff(i, H) → meetsReal_sat_l(ω, E, H, i, X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Extend_d / extend_m (ω κ E P H X) in M using I :=
  ⟪(∃ Y ∈ P, request_sat_l(ω, κ, E, H, Y)) → request_sat_l(ω, κ, E, H, X)⟫

variable {ω κ P E : M.Domain}

/-- Choose an extension for every bounded history for which it exists.
The separate induction below proves existence on every actual history. -/
theorem recurse (one : M.IsHartogsNumber pairs κ ω) (power : M.IsPowerSetOf P ω)
    (E : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo pairs F κ P ∧ ∀ i, M.mem i κ → ∀ X, Entry_d M i X F →
      ∃ H, M.IsRestrictionOf pairs H F i ∧ Extend_d pairs ω κ E P H X := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs κ P
  obtain_dep ⟨V, pv⟩ := ZF.exists_powerSet zf W
  let η := ((((Definable.nilEnv E).push ω).push κ).push E).push P
  let φ : BinarySchema 4 := {
    code := closedₛ extend_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law H X : φ.denote η H X ↔ Extend_d pairs ω κ E P H X :=
    readₛ extend_sat_l pairs Z.1 ((η.push H).push X)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := V) (Y := P) (by
    intro H _
    by_cases ok : ∃ X, M.mem X P ∧ Request_d pairs ω κ E H X
    · obtain_dep ⟨X, hx, req⟩ := ok
      exact ⟨X, hx, (law H X).mpr (fun _ => req)⟩
    exact ⟨ω, (power ω).mpr (fun _ h => h), (law H ω).mpr (fun h => (ok h).elim)⟩)
  have bounded H (h : M.IsSequenceInBelow pairs H κ P) : M.mem H V := by
    obtain_dep ⟨_, a, ha, _, seq⟩ := h
    apply (pv H).mpr
    intro p hp
    obtain_dep ⟨i, X, code⟩ := seq.1.1 p hp
    have ix : Entry_d M i X H := ⟨p, code, hp⟩
    exact (prod p).mpr ⟨i, one.1.transitive a ha i (seq.input_mem_of_pairMember ix),
      X, seq.output_mem_of_pairMember ix, code⟩
  let ρ := (Definable.nilEnv G).push G
  let ψ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have edge H X : ψ.denote ρ H X ↔ Entry_d M H X G :=
    readₛ entry_sat_l M Z.1 ((ρ.push H).push X) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨F, ⟨_, seq⟩, recs⟩ := ZF.recursiveSequenceIn_exists zf pairs ρ ψ
    (target := P) one.1 one.1 (Or.inl rfl) (by
      intro H hh
      obtain_dep ⟨X, _, hx⟩ := fn.2.2 H (bounded H hh)
      exact ⟨X, (edge H X).mpr hx, fun Y hy => fn.1.2 H Y X ((edge H Y).mp hy) hx⟩)
    (fun H X _ hx => fn.output_mem_of_pairMember ((edge H X).mp hx))
  refine ⟨F, seq, fun i hi X ix => ?_⟩
  obtain_dep ⟨H, rest, hx⟩ := recs i hi X ix
  exact ⟨H, rest, (law H X).mp (pick H X ((edge H X).mp hx))⟩

theorem tower (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (enum : M.IsSetFunctionFromTo pairs E κ P) :
    ∃ F, M.IsSetFunctionFromTo pairs F κ P ∧ ∀ i, M.mem i κ → TowerAt_d M ω E F i := by
  obtain_dep ⟨F, seq, step⟩ := recurse Z one power E
  let η := (((Definable.nilEnv E).push ω).push E).push F
  let φ : UnarySchema 3 := { code := closedₛ towerAt_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : φ.denote η i ↔ TowerAt_d M ω E F i :=
    readₛ towerAt_sat_l M Z.1 (η.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  refine ⟨F, seq, fun a ha => (law a).mp ?_⟩
  apply (one.1.mem ha).inductionWithin (φ.denote η)
  · obtain_dep ⟨C, hc⟩ := ZF.separation_exists_d zf φ.neg η a
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hc i⟩
  intro i ord le ih
  have hi := le.elim (fun eq => eq.symm ▸ ha) (fun ia => one.1.transitive a ha i ia)
  apply (law i).mpr
  intro X ix
  obtain_dep ⟨H, rest, extend⟩ := step i hi X ix
  have dom := rest.isDomainOf seq.2.1 (one.1.transitive.memberSubset hi)
  have fn : M.IsSetFunction pairs H := ⟨rest.1, fun j Y V h g =>
    seq.1.2 j Y V ((rest.2 j Y).mp h).2 ((rest.2 j V).mp g).2⟩
  obtain_dep ⟨L, range⟩ := ZF.exists_range_of_setFunction zf pairs fn dom
  have count := small_range Z (hw.isOrdinal kp) ((one.2 i ord).mp hi) fn dom range
  have prev j Y (jy : Entry_d M j Y H) : MeetsReal_d M ω E F j Y :=
    (law j).mp (ih j ((rest.2 j Y).mp jy).1) Y ((rest.2 j Y).mp jy).2
  obtain_dep ⟨U, big, almost⟩ := Mathias.countable_tower Z hw count (by
    intro Y hy
    obtain_dep ⟨j, jy⟩ := (range Y).mp hy
    exact (prev j Y jy).1) (by
    intro Y hy V hv
    obtain_dep ⟨j, jy⟩ := (range Y).mp hy
    obtain_dep ⟨k, kv⟩ := (range V).mp hv
    obtain ⟨ji, jf⟩ := (rest.2 j Y).mp jy
    obtain ⟨ki, kf⟩ := (rest.2 k V).mp kv
    rcases ord.wellOrder.linear.compare j ji k ki with eq | jk | kj
    · have same := Z.1.eq_of_same_members j k eq
      subst k
      have e := seq.1.2 j Y V jf kf
      subst V
      obtain_dep ⟨o, _, ho⟩ := hw.1.1
      exact Or.inl ⟨o, ho, fun _ h _ => h⟩
    · exact Or.inr ((prev k V kv).2.2 j jk Y jf)
    exact Or.inl ((prev j Y jy).2.2 k kj V kf))
  obtain_dep ⟨Y, _, iy⟩ := enum.2.2 i hi
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  have pool : Mathias.StemPool_d pairs ω o U :=
    ⟨fun x h => (empty x h).elim, big.1, ZF.finite_empty_l pairs zf hw empty, big.2,
      fun x h => (empty x h).elim⟩
  obtain_dep ⟨V, good, vu, side⟩ := Mathias.thin_side Z hw Y pool
  have req : Request_d pairs ω κ E H V := by
    intro j _ hj
    have eq := hj.eq Z.1 dom
    subst j
    refine ⟨⟨good.2.1, good.2.2.2.1⟩, fun Z' iz => ?_, fun k _ A ka => ?_⟩
    · exact enum.1.2 i Y Z' iy iz ▸ side
    obtain_dep ⟨n, hn, tail⟩ := almost A ((range A).mpr ⟨k, ka⟩)
    exact ⟨n, hn, fun x hx nx => tail x (vu x hx) nx⟩
  obtain ⟨inf, mono, chain⟩ := extend ⟨V, (power V).mpr good.2.1, req⟩ i hi dom
  exact ⟨inf, mono, fun j ji Y jy => chain j ji Y ((rest.2 j Y).mpr ⟨ji, jy⟩)⟩

end PPoint

end InfinitaryCombinatorics.CountableSupport
