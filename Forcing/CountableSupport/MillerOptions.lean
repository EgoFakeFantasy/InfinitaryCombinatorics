import MillerTasks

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
set_predicate Mark_d / mark_m (A H m Q) in M :=
  ⟪∃ P ∈ A, Q ⊆ P ∧ entry_sat_l(m, P, H)⟫

variable (M : Structure.{u}) in
set_predicate LaterMark_d / laterMark_m (ω A H i P Q) in M :=
  ⟪Q ⊆ P ∧ ∃ m ∈ ω, i ∈ m ∧ mark_sat_l(A, H, m, Q)⟫

variable (M : Structure.{u}) in
set_predicate Plenty_d / plenty_m (ω A H p) in M :=
  ⟪∀ P ∈ A, P ⊆ p → ∀ i ∈ ω, ∃ Q ∈ A, laterMark_sat_l(ω, A, H, i, P, Q)⟫

variable {H p N : M.Domain}

theorem options_for (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) (hp : M.mem p A)
    {n} (ψ : UnarySchema (n+1+2)) (ρ : Env M n)
    (many : ∀ P, M.mem P A → M.MemberSubset P p → ∀ i, M.mem i ω →
      ∃ Q, M.mem Q A ∧ M.MemberSubset Q P ∧ ψ.denote (((ρ.push i).push P).push p) Q) :
    ∃ N, M.mem p N ∧ M.MemberSubset N A ∧ M.CardinalLessOrEqual pairs N ω ∧
      (∀ P, M.mem P N → ∀ w, M.mem w P → ∃ Q, M.mem Q N ∧ Narrow_d M P w Q) ∧
      ∀ P, M.mem P N → ∀ i, M.mem i ω → ∃ Q, M.mem Q N ∧ ψ.denote (((ρ.push i).push P).push p) Q := by
  let θ : UnarySchema 1 := { code := closedₛ Formula.subset .newest (.bound 1) }
  let η := (Definable.nilEnv p).push p
  obtain_dep ⟨B, cut⟩ := ZF.separation_exists_d zf θ η A
  have below P : M.mem P B ↔ M.mem P A ∧ M.MemberSubset P p :=
    (cut P).trans (and_congr Iff.rfl (readₛ Formula.satisfies_subset_iff (η.push P) .newest (.bound 1)))
  have size : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have small := ZF.countable_fseq_l pairs zf hw size pos.1
  let φ : UnarySchema (0+1+2) := { code := closedₛ narrow_m (.bound 2) (.bound 3) .newest }
  have narrow w P Q : φ.denote ((((Definable.nilEnv p).push w).push P).push p) Q ↔
      Narrow_d M P w Q :=
    readₛ narrow_sat_l M (((((Definable.nilEnv p).push w).push P).push p).push Q)
      (.bound 2) (.bound 3) .newest
  obtain_dep ⟨C, hc, _⟩ := ZFC.cc_all_l pairs Z hw B
  obtain_dep ⟨V, hv, cones⟩ := labelled_club pairs Z hw small hc φ (Definable.nilEnv p)
  obtain_dep ⟨W, hw', points⟩ := labelled_club pairs Z hw size hv ψ ρ
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  obtain_dep ⟨U, unit⟩ := KP.exists_insert kp o p
  have pb := (below p).mpr ⟨hp, fun _ h => h⟩
  obtain_dep ⟨N, hn, un⟩ := hw'.unbounded U (fun x hx =>
    ((unit x).mp hx).elim (fun h => (empty x h).elim) (fun e => e.symm ▸ pb))
    (ZF.countable_insert_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
      (fun x h => (empty x h).elim)) unit)
  have pn := un p ((unit p).mpr (Or.inr rfl))
  obtain ⟨nb, count⟩ := hw'.members N hn
  obtain ⟨nv, pick⟩ := points N hn
  refine ⟨N, pn, fun P h => ((below P).mp (nb P h)).1, count, ?_, ?_⟩
  · intro P hP w wp
    obtain ⟨pa, pp⟩ := (below P).mp (nb P hP)
    have ws := ((pos.2.1 P).mp pa).1.1 w wp
    obtain_dep ⟨Q, qa, nq⟩ := cone Z hw pos pa wp
    obtain_dep ⟨R, rn, fit⟩ := (cones N nv).2 w P p ws hP pn
      ⟨Q, (below Q).mpr ⟨qa, go nq.1 pp⟩, (narrow w P Q).mpr nq⟩
    exact ⟨R, rn, (narrow w P R).mp fit⟩
  · intro P hP i hi
    obtain ⟨pa, pp⟩ := (below P).mp (nb P hP)
    obtain_dep ⟨Q, qa, qp, hq⟩ := many P pa pp i hi
    obtain_dep ⟨R, rn, fit⟩ := pick i P p hi hP pn
      ⟨Q, (below Q).mpr ⟨qa, go qp pp⟩, hq⟩
    exact ⟨R, rn, fit⟩

/-- Countably many labels suffice to follow all named positive decisions.
Closure is only required for taking cones and finding a point above i. -/
theorem options (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) (hp : M.mem p A)
    (many : Plenty_d M ω A H p) :
    ∃ N, M.mem p N ∧ M.MemberSubset N A ∧ M.CardinalLessOrEqual pairs N ω ∧
      (∀ P, M.mem P N → ∀ w, M.mem w P → ∃ Q, M.mem Q N ∧ Narrow_d M P w Q) ∧
      ∀ P, M.mem P N → ∀ i, M.mem i ω → ∃ Q, M.mem Q N ∧ LaterMark_d M ω A H i P Q := by
  let ρ := (((Definable.nilEnv p).push ω).push A).push H
  let ψ : UnarySchema (3+1+2) := {
    code := closedₛ laterMark_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest }
  have mark i P Q : ψ.denote (((ρ.push i).push P).push p) Q ↔ LaterMark_d M ω A H i P Q :=
    readₛ laterMark_sat_l M Z.1 ((((ρ.push i).push P).push p).push Q)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨N, pn, sub, count, cones, pick⟩ := options_for Z hw pos hp ψ ρ (by
    intro P pa pp i hi
    obtain_dep ⟨Q, qa, hq⟩ := many P pa pp i hi
    exact ⟨Q, qa, hq.1, (mark i P Q).mpr hq⟩)
  refine ⟨N, pn, sub, count, cones, fun P hP i hi => ?_⟩
  obtain_dep ⟨Q, qn, hq⟩ := pick P hP i hi
  exact ⟨Q, qn, (mark i P Q).mp hq⟩

variable (M : Structure.{u}) in
set_predicate PossibleMark_d / possibleMark_m (A N H P m) in M :=
  ⟪∃ Q ∈ N, Q ⊆ P ∧ mark_sat_l(A, H, m, Q)⟫

variable (M : Structure.{u}) in
set_predicate OptionSet_d / optionSet_m (ω A N H P Y) in M :=
  ⟪∀ m, m ∈ Y ↔ m ∈ ω ∧ possibleMark_sat_l(A, N, H, P, m)⟫

/-- Split all sets of possible points by a single ground real. -/
theorem split_options (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual pairs N ω)
    (many : ∀ P, M.mem P N → ∀ i, M.mem i ω → ∃ Q, M.mem Q N ∧ LaterMark_d M ω A H i P Q) :
    ∃ X, M.MemberSubset X ω ∧ ∀ P, M.mem P N → ∃ Y, OptionSet_d M ω A N H P Y ∧
      InfinitaryCombinatorics.CountableSupport.Split_d M ω Y X := by
  let η := ((((Definable.nilEnv H).push ω).push A).push N).push H
  let φ : BinarySchema 4 := {
    code := closedₛ optionSet_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read P Y : φ.denote η P Y ↔ OptionSet_d M ω A N H P Y :=
    readₛ optionSet_sat_l M Z.1 ((η.push P).push Y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W, pw⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨f, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := N) (Y := W) (by
    intro P _
    let ρ := ((((Definable.nilEnv H).push A).push N).push H).push P
    let ψ : UnarySchema 4 := {
      code := closedₛ possibleMark_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨Y, hy⟩ := ZF.separation_exists_d zf ψ ρ ω
    exact ⟨Y, (pw Y).mpr (fun m hm => ((hy m).mp hm).1), (read P Y).mpr
      (fun m => (hy m).trans (and_congr Iff.rfl
        (readₛ possibleMark_sat_l M Z.1 (ρ.push m) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)))⟩)
  obtain_dep ⟨B, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨κ, one⟩ := ZF.exists_hartogsNumber zf pairs ω
  have ord := hw.isOrdinal kp
  have wk := (one.2 ω ord).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  have no := reaping_lower Z hw one.1 (countable_bounds Z hw one) wk
    (small_range Z ord count fn.1 fn.2.1 ran)
  apply Classical.byContradiction
  intro fail
  apply no
  constructor
  · intro Y hy
    obtain_dep ⟨P, py⟩ := (ran Y).mp hy
    have opt := (read P Y).mp (law P Y py)
    refine ⟨(pw Y).mp (fn.output_mem_of_pairMember py), fun i hi => ?_⟩
    obtain_dep ⟨Q, qn, qp, m, hm, im, hit⟩ := many P (fn.input_mem_of_pairMember py) i hi
    exact ⟨m, (opt m).mpr ⟨hm, Q, qn, qp, hit⟩, im⟩
  intro X sub
  apply Classical.byContradiction
  intro all
  apply fail
  refine ⟨X, sub, fun P hp => ?_⟩
  obtain_dep ⟨Y, _, py⟩ := fn.2.2 P hp
  exact ⟨Y, (read P Y).mp (law P Y py),
    Classical.byContradiction (fun h => all ⟨Y, (ran Y).mpr ⟨P, py⟩, h⟩)⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
