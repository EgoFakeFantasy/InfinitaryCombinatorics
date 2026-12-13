import Jensen
import Lean

/-! Validate each external syntactic closure calculation anew by a
kernel-checked reflexivity proof of its exact proposition. Do not
silently accept any additional assumption in the dependency graph. -/
open Lean Elab Command in
run_elab do
  let roots := #[`InfinitaryCombinatorics.Jensen.pair_condensation,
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
