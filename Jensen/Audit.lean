import Width
import Transitions
import System
import CollapseLevels
import Lean

/-! Validate each external syntactic closure calculation anew by a
kernel-checked reflexivity proof of its exact proposition. Do not
silently accept any additional assumption in the dependency graph. -/
open Lean Elab Command in
run_elab do
  let roots := #[
    `InfinitaryCombinatorics.Jensen.Width.wrap_sat,
    `InfinitaryCombinatorics.Jensen.Width.singleton_rows,
    `InfinitaryCombinatorics.Jensen.Width.weak_of_square,
    `InfinitaryCombinatorics.Jensen.Width.limits_sat,
    `InfinitaryCombinatorics.Jensen.Width.admissible_sat,
    `InfinitaryCombinatorics.Jensen.Width.families_sat,
    `InfinitaryCombinatorics.Jensen.Width.implication_models,
    `InfinitaryCombinatorics.Jensen.Width.implication_derives,
    `InfinitaryCombinatorics.Jensen.Width.implication_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Width.select_column,
    `InfinitaryCombinatorics.Jensen.Width.thin_sat,
    `InfinitaryCombinatorics.Jensen.Width.selection_models,
    `InfinitaryCombinatorics.Jensen.Width.selection_in_L_derives,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.fits_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.bounded_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_of_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_unique,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.levels,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.closure_club,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.step_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.step_exists,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.club_levels,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.restrict_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.stable,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.at_cut,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.levels_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.clubLevels_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.initial_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.atCut_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_zfl,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_derives,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_in_L_derives,
    `InfinitaryCombinatorics.Jensen.System.atRow_sat,
    `InfinitaryCombinatorics.Jensen.System.unique,
    `InfinitaryCombinatorics.Jensen.System.assemble,
    `InfinitaryCombinatorics.Jensen.System.acc_sat,
    `InfinitaryCombinatorics.Jensen.System.trace_sat,
    `InfinitaryCombinatorics.Jensen.System.compatible_sat,
    `InfinitaryCombinatorics.Jensen.System.aligned_sat,
    `InfinitaryCombinatorics.Jensen.System.prepared_sat,
    `InfinitaryCombinatorics.Jensen.System.system_sat,
    `InfinitaryCombinatorics.Jensen.System.assembly_models,
    `InfinitaryCombinatorics.Jensen.System.assembly_derives,
    `InfinitaryCombinatorics.Jensen.System.assembly_in_L_derives,
    `InfinitaryCombinatorics.Jensen.System.generated_iff,
    `InfinitaryCombinatorics.Jensen.System.compatible_of_queries,
    `InfinitaryCombinatorics.Jensen.Thinning.relativize,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Transitions.value_unique,
    `InfinitaryCombinatorics.Jensen.Transitions.pull,
    `InfinitaryCombinatorics.Jensen.Transitions.transitive_image,
    `InfinitaryCombinatorics.Jensen.Transitions.ordinal_image,
    `InfinitaryCombinatorics.Jensen.Transitions.link_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.transition,
    `InfinitaryCombinatorics.Jensen.Transitions.increasing,
    `InfinitaryCombinatorics.Jensen.Transitions.triangle,
    `InfinitaryCombinatorics.Jensen.Transitions.nested_hulls,
    `InfinitaryCombinatorics.Jensen.Transitions.iso_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.map_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.inc_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_models,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_derives,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Thinning.label_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.records,
    `InfinitaryCombinatorics.Jensen.Thinning.least_missing,
    `InfinitaryCombinatorics.Jensen.Thinning.Label.unique,
    `InfinitaryCombinatorics.Jensen.Thinning.Label.lt_of_entry,
    `InfinitaryCombinatorics.Jensen.Thinning.first_capture,
    `InfinitaryCombinatorics.Jensen.Thinning.record_cofinal,
    `InfinitaryCombinatorics.Jensen.Thinning.label_strict,
    `InfinitaryCombinatorics.Jensen.Thinning.record_closed,
    `InfinitaryCombinatorics.Jensen.Thinning.record_short,
    `InfinitaryCombinatorics.Jensen.Thinning.records_trace,
    `InfinitaryCombinatorics.Jensen.Thinning.row_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.short_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.record_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_models,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_derives,
    `InfinitaryCombinatorics.Jensen.pair_condensation,
    `InfinitaryCombinatorics.Jensen.pair_capture_in_L,
    `InfinitaryCombinatorics.Jensen.hull_delta,
    `InfinitaryCombinatorics.Jensen.hull_pick,
    `InfinitaryCombinatorics.Jensen.injection_sat,
    `InfinitaryCombinatorics.Jensen.collapse_injections,
    `InfinitaryCombinatorics.Jensen.hull_downward,
    `InfinitaryCombinatorics.Jensen.collapse_trace,
    `InfinitaryCombinatorics.Jensen.hull_cofinal,
    `InfinitaryCombinatorics.Jensen.capture_hull,
    `InfinitaryCombinatorics.Jensen.capture,
    `InfinitaryCombinatorics.Jensen.numbered,
    `InfinitaryCombinatorics.Jensen.countable_level,
    `InfinitaryCombinatorics.Jensen.numberings,
    `InfinitaryCombinatorics.Jensen.bit_sat,
    `InfinitaryCombinatorics.Jensen.cofinal_sat,
    `InfinitaryCombinatorics.Jensen.club_sat,
    `InfinitaryCombinatorics.Jensen.bad_family,
    `InfinitaryCombinatorics.Jensen.code_targets,
    `InfinitaryCombinatorics.Jensen.hull_output,
    `InfinitaryCombinatorics.Jensen.hull_pair,
    `InfinitaryCombinatorics.Jensen.hull_right,
    `InfinitaryCombinatorics.Jensen.good_column,
    `InfinitaryCombinatorics.Jensen.diamond_sequence,
    `InfinitaryCombinatorics.Jensen.diamondSeq_sat,
    `InfinitaryCombinatorics.Jensen.diamond_sat,
    `InfinitaryCombinatorics.Jensen.diamond_zfl,
    `InfinitaryCombinatorics.Jensen.diamond_in_L,
    `InfinitaryCombinatorics.Jensen.diamond_relativized,
    `InfinitaryCombinatorics.Jensen.diamond_derives,
    `InfinitaryCombinatorics.Jensen.diamond_in_L_derives]
  let mut seen : Array Name := #[]
  let expected := #["choice", "emptySet", "extensionality", "foundation",
    "infinity", "pairing", "powerSet", "union"]
  for root in roots do
    for ax in ← collectAxioms root do
      if #[`propext, `Classical.choice, `Quot.sound].contains ax || seen.contains ax then
        continue
      let some key := expected.find? (fun k =>
        ax.toString == "YesMetaZFC.SetTheory.Axioms." ++ k ++ "._native.native_decide.ax_1")
        | throwError "Unexpected dependency {ax}"
      let info ← getConstInfo ax
      let nm := Name.str `InfinitaryCombinatorics.Jensen.Closure key
      let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      addDecl (.thmDecl { name := nm, levelParams := List.nil, type := info.type, value := proof })
      let deps ← collectAxioms nm
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in the replacement proof for {ax}"
      logInfo m!"Kernel replayed the closure proposition of {ax}"
      seen := seen.push ax
  unless seen.size == expected.size do
    throwError "Unexpected upstream closure set"
  logInfo m!"Checked {roots.size} Jensen theorems and {seen.size} external closure propositions"
