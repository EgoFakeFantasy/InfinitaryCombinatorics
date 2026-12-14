import MillerRowMarks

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
set_predicate TwoMarks_d / twoMarks_m (ω A H X j i Q) in M :=
  ⟪(∃ m ∈ ω, i ∈ m ∧ m ∈ X ∧ rowMark_sat_l(A, H, j, m, Q)) ∧
    (∃ m ∈ ω, i ∈ m ∧ ¬ m ∈ X ∧ rowMark_sat_l(A, H, j, m, Q))⟫

variable (M : Structure.{u}) in
set_predicate Assigned_d / assigned_m (ω A H X J k Q) in M :=
  ⟪∀ j i, index_sat_l(J, j, i, k) → twoMarks_sat_l(ω, A, H, X, j, i, Q)⟫

variable (M : Structure.{u}) in
set_predicate DecideRows_d / decideRows_m (ω A H B q) in M :=
  ⟪(∃ j ∈ ω, ∃ i ∈ ω, ¬ ∃ Q ∈ A, far_sat_l(ω, A, H, j, i, q, Q)) ∨
    (∃ X ∈ B, ∀ j ∈ ω, ∀ i ∈ ω, ∀ r ∈ A, r ⊆ q →
      ∃ Q ∈ A, Q ⊆ r ∧ twoMarks_sat_l(ω, A, H, X, j, i, Q))⟫

variable {H X p B : M.Domain}

theorem row_mark_down {j m Q r} (sub : M.MemberSubset r Q)
    (h : RowMark_d M A H j m Q) : RowMark_d M A H j m r := by
  obtain_dep ⟨P, hp, qp, mark⟩ := h
  exact ⟨P, hp, go sub qp, mark⟩

/-- A single subtree handles the entire sequence. Indices outside
the image of the pairing injection impose no requirement. -/
theorem resolve_rows (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (split : OmegaSplit_d M ω B) (hp : M.mem p A) (H : M.Domain) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ DecideRows_d M ω A H B q := by
  by_cases many : ∀ P, M.mem P A → M.MemberSubset P p → ∀ j, M.mem j ω →
      ∀ i, M.mem i ω → ∃ Q, M.mem Q A ∧ Far_d M ω A H j i P Q
  case neg =>
    obtain_dep ⟨P, h⟩ := Classical.not_forall.mp many
    obtain_dep ⟨pa, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨pp, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨j, h⟩ := Classical.not_forall.mp h
    obtain_dep ⟨hj, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨i, h⟩ := Classical.not_forall.mp h
    obtain_dep ⟨hi, no⟩ := Classical.not_imp.mp h
    exact ⟨P, pa, pp, Or.inl ⟨j, hj, i, hi, no⟩⟩
  obtain_dep ⟨J, sch⟩ := schedule Z hw
  obtain_dep ⟨N, pn, sub, count, cones, marks⟩ := row_options Z hw pos hp sch many
  obtain_dep ⟨X, xb, colours⟩ := colour_rows Z hw split count marks
  let η := (((((Definable.nilEnv H).push ω).push A).push H).push X).push J
  let φ : BinarySchema 5 := {
    code := closedₛ assigned_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k Q : φ.denote η k Q ↔ Assigned_d M ω A H X J k Q :=
    readₛ assigned_sat_l M Z.1 ((η.push k).push Q)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η N ω
  have tasks : LocalTasks M ω N E := by
    intro k hk P hP w wp
    by_cases used : ∃ j i, Index_d M J j i k
    case neg =>
      exact ⟨P, hP, wp, fun _ h => h, (edge k P).mpr ⟨hk, hP,
        (read k P).mpr (fun j i ji => (used ⟨j, i, ji⟩).elim)⟩⟩
    obtain_dep ⟨j, i, ji⟩ := used
    obtain ⟨hj, hi, unique⟩ := sch.2 j i k ji
    obtain_dep ⟨R, rn, narrow⟩ := cones P hP w wp
    obtain_dep ⟨m, hm, im, mx, L, ln, lr, yes⟩ := (colours R rn j hj i hi).1
    obtain_dep ⟨n, hn, ni, nx, Q, qn, ql, no⟩ := (colours L ln j hj i hi).2
    have qr := go ql lr
    obtain_dep ⟨o, ho, _⟩ := ((pos.2.1 Q).mp (sub Q qn)).2.1
    have ws := ((pos.2.1 P).mp (sub P hP)).1.1 w wp
    have wq := reaches Z hw pos (sub Q qn) ho ws (fun z hz _ => narrow.2 z (qr z hz))
    refine ⟨Q, qn, wq, go qr narrow.1, (edge k Q).mpr
      ⟨hk, qn, (read k Q).mpr (fun a b ab => ?_)⟩⟩
    obtain ⟨rfl, rfl⟩ := unique a b ab
    exact ⟨⟨m, hm, im, mx, row_mark_down ql yes⟩, n, hn, ni, nx, no⟩
  obtain_dep ⟨q, hq, qp, hit⟩ := local_fusion Z hw pos sub tasks pn
  refine ⟨q, hq, qp, Or.inr ⟨X, xb, fun j hj i hi r hr rq => ?_⟩⟩
  obtain_dep ⟨k, hk, ji⟩ := sch.1 j i hj hi
  obtain_dep ⟨P, _, edgeP, L, below, lp⟩ := hit k hk r hr rq
  have subP := ((pos.2.2.2 L P).mp lp).2.2
  obtain_dep ⟨⟨m, hm, im, mx, yes⟩, n, hn, ni, nx, no⟩ :=
    (read k P).mp ((edge k P).mp edgeP).2.2 j i ji
  exact ⟨L, below.1, ((pos.2.2.2 L r).mp below.2.2).2.2,
    ⟨m, hm, im, mx, row_mark_down subP yes⟩, n, hn, ni, nx, row_mark_down subP no⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
