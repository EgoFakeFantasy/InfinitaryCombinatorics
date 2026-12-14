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
set_predicate Both_d / both_m (ω A H X i Q) in M :=
  ⟪(∃ m ∈ ω, i ∈ m ∧ m ∈ X ∧ mark_sat_l(A, H, m, Q)) ∧
    (∃ m ∈ ω, i ∈ m ∧ ¬ m ∈ X ∧ mark_sat_l(A, H, m, Q))⟫

variable (M : Structure.{u}) in
set_predicate Resolved_d / resolved_m (ω A H q) in M :=
  ⟪(∃ i ∈ ω, ¬ ∃ Q ∈ A, laterMark_sat_l(ω, A, H, i, q, Q)) ∨
    (∃ X, X ⊆ ω ∧ ∀ i ∈ ω, ∀ r ∈ A, r ⊆ q → ∃ Q ∈ A, Q ⊆ r ∧ both_sat_l(ω, A, H, X, i, Q))⟫

variable {H X p : M.Domain}

theorem both_down {i Q r} (sub : M.MemberSubset r Q)
    (h : Both_d M ω A H X i Q) : Both_d M ω A H X i r := by
  obtain_dep ⟨⟨m, hm, im, mx, P, hp, qp, mp⟩, n, hn, ni, nx, L, hl, ql, nl⟩ := h
  exact ⟨⟨m, hm, im, mx, P, hp, go sub qp, mp⟩, n, hn, ni, nx, L, hl, go sub ql, nl⟩

/-- For a table giving unboundedly many possible points below every
refinement, make hits in both colours dense below a single fusion. -/
theorem resolve (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (hp : M.mem p A) (H : M.Domain) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ Resolved_d M ω A H q := by
  by_cases many : Plenty_d M ω A H p
  case neg =>
    obtain_dep ⟨P, h⟩ := Classical.not_forall.mp many
    obtain_dep ⟨pa, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨pp, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨i, h⟩ := Classical.not_forall.mp h
    obtain_dep ⟨hi, no⟩ := Classical.not_imp.mp h
    exact ⟨P, pa, pp, Or.inl ⟨i, hi, no⟩⟩
  obtain_dep ⟨N, pn, sub, count, cones, marks⟩ := options Z hw pos hp many
  obtain_dep ⟨X, xw, split⟩ := split_options Z hw count marks
  let η := ((((Definable.nilEnv H).push ω).push A).push H).push X
  let φ : BinarySchema 4 := {
    code := closedₛ both_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i Q : φ.denote η i Q ↔ Both_d M ω A H X i Q :=
    readₛ both_sat_l M Z.1 ((η.push i).push Q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η N ω
  have tasks : LocalTasks M ω N E := by
    intro i hi P hP w wp
    obtain_dep ⟨R, rn, narrow⟩ := cones P hP w wp
    obtain_dep ⟨Y, opt, colour⟩ := split R rn
    obtain_dep ⟨m, my, im, mx⟩ := (colour i hi).1
    obtain_dep ⟨hm, B, bn, br, L, hl, bl, ml⟩ := (opt m).mp my
    obtain_dep ⟨Y', opt', colour'⟩ := split B bn
    obtain_dep ⟨n, ny, ni, nx⟩ := (colour' i hi).2
    obtain_dep ⟨hn, Q, qn, qb, mark⟩ := (opt' n).mp ny
    have qr := go qb br
    obtain_dep ⟨o, ho, _⟩ := ((pos.2.1 Q).mp (sub Q qn)).2.1
    have ws := ((pos.2.1 P).mp (sub P hP)).1.1 w wp
    have wq := reaches Z hw pos (sub Q qn) ho ws (fun z hz _ => narrow.2 z (qr z hz))
    exact ⟨Q, qn, wq, go qr narrow.1, (edge i Q).mpr ⟨hi, qn, (read i Q).mpr
      ⟨⟨m, hm, im, mx, L, hl, go qb bl, ml⟩, n, hn, ni, nx, mark⟩⟩⟩
  obtain_dep ⟨q, hq, qp, hit⟩ := local_fusion Z hw pos sub tasks pn
  refine ⟨q, hq, qp, Or.inr ⟨X, xw, fun i hi r hr rq => ?_⟩⟩
  obtain_dep ⟨P, _, ip, B, below, bp⟩ := hit i hi r hr rq
  exact ⟨B, below.1, ((pos.2.2.2 B r).mp below.2.2).2.2,
    both_down ((pos.2.2.2 B P).mp bp).2.2 ((read i P).mp ((edge i P).mp ip).2.2)⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
