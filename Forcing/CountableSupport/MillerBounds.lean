import MillerOptions

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable (M : Structure.{u}) in
set_predicate Output_d / output_m (A H i v Q) in M :=
  ⟪∃ a, kpair_sat_l(a, i, v) ∧ mark_sat_l(A, H, a, Q)⟫

variable (M : Structure.{u}) in
set_predicate AtInput_d / atInput_m (ω A H i P Q) in M :=
  ⟪Q ⊆ P ∧ ∃ v ∈ ω, output_sat_l(A, H, i, v, Q)⟫

variable (M : Structure.{u}) in
set_predicate TotalBelow_d / totalBelow_m (ω A H p) in M :=
  ⟪∀ P ∈ A, P ⊆ p → ∀ i ∈ ω, ∃ Q ∈ A, atInput_sat_l(ω, A, H, i, P, Q)⟫

variable (M : Structure.{u}) in
set_predicate OptionValue_d / optionValue_m (A N H P i v) in M :=
  ⟪∃ Q ∈ N, Q ⊆ P ∧ output_sat_l(A, H, i, v, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Approx_d / approx_m (ω A N H P f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, ω, ω) ∧
    ∀ i v, entry_sat_l(i, v, f) → optionValue_sat_l(A, N, H, P, i, v)⟫

variable (M : Structure.{u}) in
set_predicate Ahead_d / ahead_m (ω A H g k Q) in M :=
  ⟪∃ i ∈ ω, k ∈ i ∧ ∃ v u, entry_sat_l(i, u, g) ∧ v ∈ u ∧ output_sat_l(A, H, i, v, Q)⟫

variable {p H N B : M.Domain}

theorem approximate (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual pairs N ω)
    (many : ∀ P, M.mem P N → ∀ i, M.mem i ω → ∃ Q, M.mem Q N ∧ AtInput_d M ω A H i P Q) :
    ∃ h, M.IsSetFunctionFromTo pairs h ω ω ∧
      ∀ P, M.mem P N → ∃ f, Approx_d pairs ω A N H P f ∧ Strict_d M ω f h := by
  let η := ((((Definable.nilEnv H).push ω).push A).push N).push H
  let φ : BinarySchema 4 := {
    code := closedₛ approx_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read P f : φ.denote η P f ↔ Approx_d pairs ω A N H P f :=
    readₛ approx_sat_l pairs Z.1 ((η.push P).push f)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W, space⟩ := ZF.exists_functionSpace zf pairs ω ω
  obtain_dep ⟨J, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := N) (Y := W) (by
    intro P hp
    let ρ := ((((Definable.nilEnv H).push A).push N).push H).push P
    let ψ : BinarySchema 4 := {
      code := closedₛ optionValue_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have point i v : ψ.denote ρ i v ↔ OptionValue_d M A N H P i v :=
      readₛ optionValue_sat_l M Z.1 ((ρ.push i).push v)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨f, ff, pick⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := ω) (Y := ω) (by
      intro i hi
      obtain_dep ⟨Q, qn, qp, v, hv, hit⟩ := many P hp i hi
      exact ⟨v, hv, (point i v).mpr ⟨Q, qn, qp, hit⟩⟩)
    exact ⟨f, (space f).mpr ff, (read P f).mpr
      ⟨ff, fun i v iv => (point i v).mp (pick i v iv)⟩⟩)
  obtain_dep ⟨Y, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨κ, one⟩ := ZF.exists_hartogsNumber zf pairs ω
  have ord := hw.isOrdinal kp
  have wk := (one.2 ω ord).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  obtain_dep ⟨h, hf, bound⟩ := countable_bounds Z hw one ω Y wk
    (small_range Z ord count fn.1 fn.2.1 ran) (by
      intro f hy
      obtain_dep ⟨P, pf⟩ := (ran f).mp hy
      exact (space f).mp (fn.output_mem_of_pairMember pf))
  refine ⟨h, hf, fun P hp => ?_⟩
  obtain_dep ⟨f, _, pf⟩ := fn.2.2 P hp
  exact ⟨f, (read P f).mp (law P f pf), bound f ((ran f).mpr ⟨P, pf⟩)⟩

/-- Every ground g escaping the same bound h can beat the name arbitrarily
late below every label. The next fusion may depend on g. -/
theorem ahead_options (hw : M.IsOmega ω) {f g h k}
    (fg : M.IsSetFunctionFromTo pairs g ω ω) (fh : M.IsSetFunctionFromTo pairs h ω ω)
    (escape : ¬ LeStar M ω g h) (hk : M.mem k ω) {P}
    (approx : Approx_d pairs ω A N H P f) (lt : Strict_d M ω f h) :
    ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Ahead_d M ω A H g k Q := by
  obtain_dep ⟨n, hn, later⟩ := lt
  obtain_dep ⟨l, hl, kl, nl⟩ := above_two Z hw hk hn
  apply Classical.byContradiction
  intro no
  apply escape
  refine ⟨l, hl, fun i hi li u y iu iy => ?_⟩
  obtain_dep ⟨v, hv, iv⟩ := approx.1.2.2 i hi
  obtain_dep ⟨Q, qn, qp, output⟩ := approx.2 i v iv
  have ord := hw.isOrdinal kp
  have tr := (ord.mem hi).transitive l li
  have vy := later i hi (tr n nl) v y iv iy
  rcases ord.wellOrder.linear.compare u (fg.output_mem_of_pairMember iu) v hv with eq | uv | vu
  · exact Or.inr ((Z.1.eq_of_same_members u v eq).symm ▸ vy)
  · exact Or.inr ((ord.mem (fh.output_mem_of_pairMember iy)).transitive v vy u uv)
  · exact (no ⟨Q, qn, qp, i, hi, tr k kl, v, u, iu, vu, output⟩).elim

variable (M : Structure.{u}) in
set_predicate Wins_d / wins_m (ω A H B q) in M :=
  ⟪(∃ i ∈ ω, ¬ ∃ Q ∈ A, atInput_sat_l(ω, A, H, i, q, Q)) ∨
    (∃ g ∈ B, ∀ k ∈ ω, ∀ r ∈ A, r ⊆ q → ∃ Q ∈ A, Q ⊆ r ∧ ahead_sat_l(ω, A, H, g, k, Q))⟫

/-- The dense dichotomy works with arbitrary tables, even when some
values are incompatible or there is no interpretation as a function. -/
theorem win (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (hp : M.mem p A) (H : M.Domain) (unb : UnboundedFamily pairs ω B) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ Wins_d M ω A H B q := by
  by_cases many : TotalBelow_d M ω A H p
  case neg =>
    obtain_dep ⟨P, h⟩ := Classical.not_forall.mp many
    obtain_dep ⟨pa, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨pp, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨i, h⟩ := Classical.not_forall.mp h
    obtain_dep ⟨hi, no⟩ := Classical.not_imp.mp h
    exact ⟨P, pa, pp, Or.inl ⟨i, hi, no⟩⟩
  let ρ := (((Definable.nilEnv p).push ω).push A).push H
  let ψ : UnarySchema (3+1+2) := {
    code := closedₛ atInput_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest }
  have mark i P Q : ψ.denote (((ρ.push i).push P).push p) Q ↔ AtInput_d M ω A H i P Q :=
    readₛ atInput_sat_l M Z.1 ((((ρ.push i).push P).push p).push Q)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨N, pn, sub, count, cones, pick⟩ := options_for Z hw pos hp ψ ρ (by
    intro P pa pp i hi
    obtain_dep ⟨Q, qa, hq⟩ := many P pa pp i hi
    exact ⟨Q, qa, hq.1, (mark i P Q).mpr hq⟩)
  obtain_dep ⟨h, fh, approx⟩ := approximate Z hw count (A := A) (H := H) (by
    intro P hP i hi
    obtain_dep ⟨Q, qn, hq⟩ := pick P hP i hi
    exact ⟨Q, qn, (mark i P Q).mp hq⟩)
  obtain_dep ⟨g, gb, escape⟩ := unb.2 h fh
  let η := ρ.push g
  let φ : BinarySchema 4 := {
    code := closedₛ ahead_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k Q : φ.denote η k Q ↔ Ahead_d M ω A H g k Q :=
    readₛ ahead_sat_l M Z.1 ((η.push k).push Q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η N ω
  have tasks : LocalTasks M ω N E := by
    intro k hk P hP w wp
    obtain_dep ⟨R, rn, narrow⟩ := cones P hP w wp
    obtain_dep ⟨f, ff, lt⟩ := approx R rn
    obtain_dep ⟨Q, qn, qr, hit⟩ := ahead_options Z hw (unb.1 g gb) fh escape hk ff lt
    obtain_dep ⟨o, ho, _⟩ := ((pos.2.1 Q).mp (sub Q qn)).2.1
    have ws := ((pos.2.1 P).mp (sub P hP)).1.1 w wp
    have wq := reaches Z hw pos (sub Q qn) ho ws (fun z hz _ => narrow.2 z (qr z hz))
    exact ⟨Q, qn, wq, go qr narrow.1, (edge k Q).mpr ⟨hk, qn, (read k Q).mpr hit⟩⟩
  obtain_dep ⟨q, hq, qp, hit⟩ := local_fusion Z hw pos sub tasks pn
  refine ⟨q, hq, qp, Or.inr ⟨g, gb, fun k hk r hr rq => ?_⟩⟩
  obtain_dep ⟨P, _, ip, Q, below, qp'⟩ := hit k hk r hr rq
  obtain_dep ⟨i, hi, ki, v, u, iu, vu, a, pair, L, hl, pl, al⟩ :=
    (read k P).mp ((edge k P).mp ip).2.2
  exact ⟨Q, below.1, ((pos.2.2.2 Q r).mp below.2.2).2.2, i, hi, ki, v, u, iu, vu,
    a, pair, L, hl, go ((pos.2.2.2 Q P).mp qp').2.2 pl, al⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
