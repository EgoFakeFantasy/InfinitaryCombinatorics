import Cone

/-! Collect the level requirements in the model, apply MA, and close
the resulting directed set under predecessors in the original tree. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u

section
variable (M : Structure.{u})

set_predicate Reaches_d[M] / reaches_m (P R H i t) in M :=
  ⟪∃ y ∈ P, entry_sat_l(y, i, H) ∧ entry_sat_l(t, y, R)⟫

set_predicate Row_d[M] / row_m (P R H Q i D) in M :=
  ⟪∀ t, t ∈ D ↔ (t ∈ Q ∧ Reaches_d(P, R, H, i, t))⟫

set_predicate Ancestor_d[M] / ancestor_m (R G y) in M :=
  ⟪∃ t ∈ G, entry_sat_l(t, y, R)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H : M.Domain}
include C

/-- The family consists exactly of the level requirements. Repeated
requirements are harmless because only an upper bound is needed. -/
theorem level_family (P R H Q : M.Domain) (ord : M.IsOrdinal κ) :
    ∃ D, M.CardinalLessOrEqual I D κ ∧
      (∀ d, M.mem d D → ∃ i, M.mem i κ ∧ Row_d M P R H Q i d) ∧
      ∀ i, M.mem i κ → ∃ d, M.mem d D ∧ Row_d M P R H Q i d := by
  obtain ⟨Y, power⟩ := ZF.exists_powerSet Z Q
  let ρ : Env M 4 := ⟨fun i => [P,R,H,Q].get i, fun _ => P⟩
  let φ : BinarySchema 4 :=
    { code := closedₛ row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat i d : φ.denote ρ i d ↔ Row_d M P R H Q i d := readₛ row_sat_l M C.1 ..
  have total i (_ : M.mem i κ) : ∃ d, M.mem d Y ∧ φ.denote ρ i d := by
    let σ : Env M 4 := ⟨fun j => [P,R,H,i].get j, fun _ => P⟩
    let ψ : UnarySchema 4 :=
      { code := closedₛ reaches_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
    obtain ⟨d, mem⟩ := ZF.separation_exists_d Z ψ σ Q
    exact ⟨d, (power d).mpr (fun t ht => ((mem t).mp ht).1),
      (sat i d).mpr (fun t =>
        (mem t).trans (and_congr_right fun _ => readₛ reaches_sat_l M C.1 ..))⟩
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  obtain ⟨D, range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have into : M.IsSetFunctionFromTo I f κ D := ⟨fn.1, fn.2.1, fun i hi =>
    (fn.2.2 i hi).imp fun d hd => ⟨(range d).mpr ⟨i, hd.2⟩, hd.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I f κ D := fun d hd =>
    ((range d).mp hd).imp fun i h => ⟨fn.input_mem_of_pairMember h, h⟩
  obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I κ
  exact ⟨D, ZF.ordinal_image_bound_l I Z ord ⟨g, hg.1⟩ into onto,
    fun d hd => (onto d hd).imp fun i h => ⟨h.1, (sat i d).mp (spec i d h.2)⟩,
    fun i hi => (into.2.2 i hi).imp fun d h => ⟨h.1, (sat i d).mp (spec i d h.2)⟩⟩

theorem ma_branch {η : M.Domain} (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (hs : M.IsCardinalSuccessor I η κ) (ma : Ma_d M I ω η)
    (T : Tree_d M κ P R H) (cc : Ccc_d M I ω P R P) :
    ∃ B, Branch_d M κ P R H B := by
  obtain_dep ⟨Q, S, nonempty, order, ccc, sub, edge, dense⟩ := good_cone C hw hk T cc
  obtain_dep ⟨D, small, rows, allRows⟩ := level_family C P R H Q hk.1
  have bound : ¬ M.CardinalLessOrEqual I η D := by
    rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := small
    exact hs.1.2 κ hs.2.1 (ZF.equinumerous_of_cardinalLessOrEqual Z I
      (ZF.exists_inclusionInjection Z I (hs.1.1.transitive.memberSubset hs.2.1))
      (ZF.exists_compositionInjection Z I hf hg))
  have req d (hd : M.mem d D) : Dense_set_d M Q S Q d := by
    obtain_dep ⟨i, hi, row⟩ := rows d hd
    refine ⟨fun x hx => ⟨((row x).mp hx).1, ne_of_mem C ((row x).mp hx).1⟩, ?_⟩
    intro x hx _
    obtain_dep ⟨t, tx, hit⟩ := dense x hx i hi
    exact ⟨t, tx, (row t).mpr ⟨tx.1, hit⟩⟩
  obtain_dep ⟨G, filter, meets⟩ := ma Q S D nonempty order ccc bound req
  let ρ : Env M 2 := ⟨fun i => [R,G].get i, fun _ => R⟩
  let φ : UnarySchema 2 := { code := closedₛ ancestor_m (.bound 1) (.bound 2) .newest }
  obtain ⟨B, mem⟩ := ZF.separation_exists_d Z φ ρ P
  have branch x : M.mem x B ↔ M.mem x P ∧ Ancestor_d M R G x :=
    (mem x).trans (and_congr_right fun _ => readₛ ancestor_sat_l M C.1 ..)
  have inP t ht := sub t (filter.1 t ht).1
  refine ⟨B, fun x hx => ((branch x).mp hx).1, ?_, ?_⟩
  · intro x hx y hy
    obtain_dep ⟨xp, r, hr, rx⟩ := (branch x).mp hx
    obtain_dep ⟨yp, s, hs', sy⟩ := (branch y).mp hy
    obtain_dep ⟨t, ht, tr, ts⟩ := filter.2.2.2 r s hr hs'
    have tp := inP t ht
    have tx := T.1.trans t r x tp (inP r hr) xp ((edge t r).mp tr).2.2 rx
    have ty := T.1.trans t s y tp (inP s hs') yp ((edge t s).mp ts).2.2 sy
    exact T.2.1 x y xp yp ⟨t, ⟨tp, ne_of_mem C tp, tx⟩, ty⟩
  · intro i hi
    obtain_dep ⟨d, hd, row⟩ := allRows i hi
    obtain_dep ⟨t, ht, td⟩ := meets d hd
    obtain_dep ⟨y, hy, yi, ty⟩ := ((row t).mp td).2
    exact ⟨y, (branch y).mpr ⟨hy, t, ht, ty⟩, yi⟩

end InfinitaryCombinatorics.Suslin
