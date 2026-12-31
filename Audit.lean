import InfinitaryCombinatorics
import InfinitaryCombinatorics.Compatibility
import InfinitaryCombinatorics.PCF
import InfinitaryCombinatorics.Forcing.Boolean
import InfinitaryCombinatorics.Constructible
import InfinitaryCombinatorics.InnerModel
import Formalizations
import Checks.Names
import Lean

/-! Axiom audit: checks that every project declaration depends only on `propext`, `Classical.choice`
and `Quot.sound`, and that the paper-facing theorems are present. -/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let required := Checks.Names.required
  for name in required do
    unless env.contains name do
      throwError "Required declaration missing: {name}"
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    -- Also include private declarations and generated structure eliminators.
    let components := name.toString.splitOn "."
    if components.contains "InfinitaryCombinatorics" || components.contains "Formalizations" ||
        components.contains "R0" || components.contains "PcfProject" || components.contains "PullbackSpectrumMAD" then
      declarations := declarations + 1
      if info.isTheorem then
        theorems := theorems + 1
      let axioms ← collectAxioms name
      for ax in axioms do
        unless permitted.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
        unless used.contains ax do
          used := used.push ax
      if info.isTheorem then
        logInfo m!"{name}: {axioms}"
  unless theorems > 0 do
    throwError "No project theorem declarations were audited"
  logInfo m!"Kernel audit passed: {declarations} declarations, {theorems} theorem constants; axioms: {used}"
