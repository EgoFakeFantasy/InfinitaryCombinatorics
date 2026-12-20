import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverGap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # A normal measure gives a total relative Jensen predicate

Everything in this file happens in the given ZFC model. First pass from
a partial relation on a measure-one set to a regressive function there.
Then use the upstream restriction to the trace on the relative hierarchy.
This removes any dependence on the original predicate from the final
description of the levels. -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.FilterZF

variable (hE : Extensional M) in
set_predicate SelectEntry / selectEntry_m (A f x y) in M using hE :=
  ⟪x ∈ A → y ∈ x ∧ rd_entry0_sat_l(x, y, f)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {κ U : M.Domain}

include C in
private theoremₛ pressRelation (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U)
    {A f} (large : M.mem A U)
    (old : ∀ i, M.mem i A → ∃ y, M.mem y i ∧ Rd_entry_d i y f) :
    ∃ y V, M.mem y κ ∧ M.mem V U ∧ ∀ i, M.mem i V → Rd_entry_d i y f := by
  let φ : BinarySchema 2 := ⟨closedₛ selectEntry_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => f), fun _ => A⟩
  have read x y : φ.denote ρ x y ↔ SelectEntry A f x y := readₛ selectEntry_sat_l Z.1 ..
  obtain_dep ⟨g, fn, choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := κ) (Y := κ) (by
    intro x h
    by_cases m : M.mem x A
    · obtain_dep ⟨y, yx, edge⟩ := old x m
      exact ⟨y, hκ.transitive x h y yx, (read x y).mpr (fun _ => ⟨yx, edge⟩)⟩
    exact ⟨x, h, (read x x).mpr (fun hx => (m hx).elim)⟩)
  have edge x y (h : Rd_entry_d x y g) := (read x y).mp (choose x y h)
  obtain_dep ⟨y, V, yk, vu, fiber⟩ := measure.normal A g large (fn0_of_function_l k fn)
    (fun x y xa xy => (edge x y xy xa).1)
  exact ⟨y, V, yk, vu, fun i iv =>
    (edge i y ((fiber i).mp iv).2 ((fiber i).mp iv).1).2⟩

include C in
theoremₛ normalOn (hκ : M.IsOrdinal κ) (measure : Nm_measure_d κ U) (B : M.Domain) :
    Dj_normal_d κ B U := by
  obtainₛ P, pow := ⟪𝒫(κ)⟫ via Z
  refine ⟨hκ, measure.ultra.source_l k ⟨P, pow⟩ B, ?_,
    fun _ _ large _ => pressRelation C hκ measure large⟩
  intro x xκ
  obtainₛ T, tail := ⟪i ∈ κ | x ∈ i⟫ via Z
  obtainₛ D, diff := ⟪i ∈ κ | i ∉ T⟫ via Z
  rcases maximal_decides_d k pow measure.ultra (fun i h => ((tail i).mp h).1) diff with t | d
  · exact ⟨T, t, fun i it => ((tail i).mp it).2⟩
  obtain_dep ⟨i, m, xi⟩ := nm_large_unbounded_l Z hκ measure.ultra
    measure.nonprincipal measure.complete d x xκ
  exact (((diff i).mp m).2 ((tail i).mpr ⟨((diff i).mp m).1, xi⟩)).elim

/-- The normalized predicate is replaced by its own trace. This is needed
for upward transfer of the *same* measure through a full membership map. -/
theoremₛ measuredLevel (meas : Measurable_d I κ) :
    ∃ w V, M.IsOmega w ∧ M.mem w κ ∧ Dj_total_d κ V V := by
  obtain_dep ⟨U, ultra, non, complete, normal⟩ :=
    measurable_normal_l I (ZFC.models_zfdc_l C) meas
  obtain_dep ⟨card, w, _, hw, wk, _⟩ := meas
  obtainₛ Q, prod := ⟪κ ×ₖ κ⟫ via Z
  obtainₛ S, un := ⟪κ ∪ Q⟫ via k
  obtainₛ B, pow := ⟪𝒫(S)⟫ via Z
  have h := normalOn C card.1 (U := U) ⟨ultra, non, complete, normal⟩ B
  obtain_dep ⟨V, vu, pred, same⟩ := ja_union_trace_l Z U
  obtain_dep ⟨a, X, oa, level, mem⟩ := vu
  refine ⟨w, V, hw, wk, ja_member_ordinal_l Z V card.1,
    ⟨a, X, oa, (same a X oa).mp level, mem⟩, ?_⟩
  intro b Y ob vy ky vv
  have lev := (same b Y ob).mpr vy
  have st := h.stage_l Z ⟨b, ob, lev⟩ ky prod (by
    intro R _ sub
    apply (pow R).mpr
    intro i m
    exact (un i).mpr (sub.imp (fun r => r i m) (fun r => r i m)))
  have cut : Ra_cut_d U Y V := ⟨fun x xv =>
    ⟨ja_value_trans_l (ZF.models_kpi_l Z) lev V vv x xv, ((pred x).mp xv).1⟩,
    fun x xy xu => (pred x).mpr ⟨xu, b, Y, ob, lev, xy⟩⟩
  exact st.restrict_l Z ob lev (fun _ m => m) ky cut

end InfinitaryCombinatorics.DoddJensen
