import MillerFan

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Forecast_d / forecast_m (ω A N H P Y) in M using I :=
  ⟪∃ t ∈ P, split_sat_l(ω, P, t) ∧ predict_sat_l(ω, A, N, H, P, t, Y)⟫

variable (M : Structure.{u}) in
set_predicate Colour_d / colour_m (A H C x Q) in M :=
  ⟪(x ∈ C → mark_sat_l(A, H, x, Q)) ∧ (¬ x ∈ C → off_sat_l(A, H, x, Q))⟫

variable (M : Structure.{u}) in
set_predicate Block_d / block_m (A H B C k i Q) in M :=
  ⟪∀ x ∈ B, k ∈ x → ¬ i ∈ x → colour_sat_l(A, H, C, x, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Preferred_d / preferred_m (ω A N H B C P t k) in M using I :=
  ⟪t ∈ P ∧ split_sat_l(ω, P, t) ∧
    ∀ i ∈ ω, ∃ m ∈ ω, i ∈ m ∧ ∃ w ∈ P, fseq_end_sat_l(ω, w, t, m) ∧
      ∃ Q ∈ N, narrow_sat_l(P, w, Q) ∧ block_sat_l(A, H, B, C, k, i, Q)⟫

variable {N H B C p : M.Domain}

def Favoured (I : kpair_convention_l.Interpretation M) (ω A N H B C P : M.Domain) : Prop :=
  ∃ t k, M.mem k ω ∧ Preferred_d I ω A N H B C P t k

theorem colour_down {P Q x} (sub : M.MemberSubset Q P) (h : Colour_d M A H C x P) :
    Colour_d M A H C x Q :=
  ⟨fun hx => mark_down sub (h.1 hx), fun hx => off_down sub (h.2 hx)⟩

/-- If a forecast is constant on a tail of B, arbitrary initial
blocks of this tail can be decided above arbitrarily large children. -/
theorem favour (hw : M.IsOmega ω) (sub : M.MemberSubset B ω) {Y}
    (forecast : Forecast_d pairs ω A N H p Y) {k} (hk : M.mem k ω)
    (tail : ∀ x, M.mem x B → M.mem k x → (M.mem x Y ↔ M.mem x C)) :
    Favoured pairs ω A N H B C p := by
  obtain_dep ⟨t, ht, split, guess⟩ := forecast
  refine ⟨t, k, hk, ht, split, fun i hi => ?_⟩
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨m, hm, im, w, wp, ext, Q, qn, nq, bits⟩ := guess j hj i hi
  refine ⟨m, hm, im, w, wp, ext, Q, qn, nq, fun x hx kx notLt => ?_⟩
  have xj : M.mem x j := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare x (sub x hx) i hi with eq | xi | ix
    · exact (ij x).mpr (Or.inr eq)
    · exact (ij x).mpr (Or.inl xi)
    exact (notLt ix).elim
  exact ⟨fun h => (bits x xj).1 ((tail x hx kx).mpr h),
    fun h => (bits x xj).2 (fun y => h ((tail x hx kx).mp y))⟩

/-- First thin simultaneously for all forecasts. Either positive trees
are dense among the labels or one label has only negative refinements. -/
theorem preference (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (dec : Deciding M ω A H N) (pn : M.mem p N) (count : M.CardinalLessOrEqual pairs N ω) :
    ∃ B C R, InfiniteReal_d M ω B ∧ (C = ω ∨ ∀ x, ¬ M.mem x C) ∧ M.mem R N ∧
      M.MemberSubset R p ∧ ∀ P, M.mem P N → M.MemberSubset P R →
        ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B C Q := by
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf ω
  let η := ((((Definable.nilEnv H).push ω).push A).push N).push H
  let φ : BinarySchema 4 := {
    code := closedₛ forecast_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law P Y : φ.denote η P Y ↔ Forecast_d pairs ω A N H P Y :=
    readₛ forecast_sat_l pairs Z.1 ((η.push P).push Y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := N) (Y := W) (by
    intro P hp
    have tree := (pos.2.1 P).mp (dec.sub P hp)
    obtain_dep ⟨o, ho, _⟩ := tree.2.1
    obtain_dep ⟨t, ht, _, split⟩ := tree.2.2 o ho
    obtain_dep ⟨Y, sub, guess⟩ := predict Z hw dec hp split
    exact ⟨Y, (power Y).mpr sub, (law P Y).mpr ⟨t, ht, split, guess⟩⟩)
  obtain_dep ⟨L, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨B, sub, big, hom⟩ := Mathias.countable_unsplit Z hw
    (small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran)
  by_cases yes : ∀ P, M.mem P N → M.MemberSubset P p →
      ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B ω Q
  · exact ⟨B, ω, p, ⟨sub, big⟩, Or.inl rfl, pn, fun _ h => h, yes⟩
  obtain_dep ⟨R, h⟩ := Classical.not_forall.mp yes
  obtain_dep ⟨rn, h⟩ := Classical.not_imp.mp h
  obtain_dep ⟨rp, none⟩ := Classical.not_imp.mp h
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  refine ⟨B, o, R, ⟨sub, big⟩, Or.inr empty, rn, rp, fun P hp pr => ?_⟩
  obtain_dep ⟨Y, _, py⟩ := fn.2.2 P hp
  have forecast := (law P Y).mp (pick P Y py)
  obtain_dep ⟨k, hk, tail⟩ := hom Y ((ran Y).mpr ⟨P, py⟩)
  rcases tail with all | no
  · exact (none ⟨P, hp, pr, favour Z hw sub forecast hk
      (fun x hx kx => ⟨fun _ => sub x hx, fun _ => all x hx kx⟩)⟩).elim
  exact ⟨P, hp, fun _ h => h, favour Z hw sub forecast hk
    (fun x hx kx => ⟨fun h => (no x hx kx h).elim, fun h => (empty x h).elim⟩)⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
