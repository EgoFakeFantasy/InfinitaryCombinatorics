import MadDiagonal

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

variable (M : Structure.{u}) in
set_predicate Candidate_d / candidate_m (w S E i H X) in M :=
  ⟪infiniteReal_sat_l(w, X) ∧
    (∀ a ∈ S, ¬ meetsInf_sat_l(w, X, a)) ∧
    (∀ j ∈ i, ∀ a, entry_sat_l(j, a, H) → ¬ meetsInf_sat_l(w, X, a)) ∧
    ∃ R, entry_sat_l(R, i, E) ∧ hitsRows_sat_l(w, R, X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ChooseAt_d / chooseAt_m (w κ S E P H X) in M using I :=
  ⟪∀ i ∈ κ, Formula.satisfies_isDomain_iff(i, H) →
    (X ∈ S ∨ candidate_sat_l(w, S, E, i, H, X)) ∧
    ((∃ Y ∈ P, candidate_sat_l(w, S, E, i, H, Y)) → candidate_sat_l(w, S, E, i, H, X))⟫

variable {w κ S E P : M.Domain}

/-- Run over the internal first uncountable ordinal. A missed request
repeats a seed member; repetition never adds a new set. Thus we need
not decide whether a row will stay positive during the recursion. -/
theorem choose_history (one : M.IsHartogsNumber pairs κ w)
    (sub : M.MemberSubset S P) (seed : ∃ x, M.mem x S)
    (E : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo pairs F κ P ∧ ∀ i, M.mem i κ → ∀ X, Entry_d M i X F →
      (M.mem X S ∨ Candidate_d M w S E i F X) ∧
      ((∃ Y, M.mem Y P ∧ Candidate_d M w S E i F Y) → Candidate_d M w S E i F X) := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs κ P
  obtain_dep ⟨V, pv⟩ := ZF.exists_powerSet zf W
  let η := (((((Definable.nilEnv E).push w).push κ).push S).push E).push P
  let φ : BinarySchema 5 := {
    code := closedₛ chooseAt_m (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have law H X : φ.denote η H X ↔ ChooseAt_d pairs w κ S E P H X :=
    readₛ chooseAt_sat_l pairs Z.1 ((η.push H).push X)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := V) (Y := P) (by
    intro H _
    by_cases ok : ∃ i, M.mem i κ ∧ M.IsDomainOf pairs i H ∧ ∃ Y, M.mem Y P ∧ Candidate_d M w S E i H Y
    · obtain_dep ⟨i, _, dom, X, hx, req⟩ := ok
      refine ⟨X, hx, (law H X).mpr (fun j _ hj => ?_)⟩
      have same := hj.eq Z.1 dom
      subst j
      exact ⟨Or.inr req, fun _ => req⟩
    obtain_dep ⟨x, xs⟩ := seed
    exact ⟨x, sub x xs, (law H x).mpr (fun i hi dom =>
      ⟨Or.inl xs, fun ex => (ok ⟨i, hi, dom, ex⟩).elim⟩)⟩)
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
  have dom := rest.isDomainOf seq.2.1 (one.1.transitive.memberSubset hi)
  obtain ⟨good, force⟩ := (law H X).mp (pick H X ((edge H X).mp hx)) i hi dom
  have full Y : Candidate_d M w S E i H Y ↔ Candidate_d M w S E i F Y := by
    constructor
    · rintro ⟨big, sd, rows, hit⟩
      exact ⟨big, sd, fun j ji a ja => rows j ji a ((rest.2 j a).mpr ⟨ji, ja⟩), hit⟩
    rintro ⟨big, sd, rows, hit⟩
    exact ⟨big, sd, fun j ji a ja => rows j ji a ((rest.2 j a).mp ja).2, hit⟩
  refine ⟨good.imp_right (full X).mp, ?_⟩
  rintro ⟨Y, yp, hy⟩
  exact (full X).mp (force ⟨Y, yp, (full Y).mpr hy⟩)

end Mad

end InfinitaryCombinatorics.CountableSupport
