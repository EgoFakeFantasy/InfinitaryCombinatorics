import Suslin
import Lean

open InfinitaryCombinatorics.Suslin
#check ma_implies_sh
#check sh_consistent
#check not_derives_negSH
#check diamond_implies_negSH
#check constructible_negSH
#check opposite_models
#print axioms sh_consistency
#print axioms sh_independent
#check lineToTree
#check treeToLine
#check opposite_line_models
#print axioms interval_equivalence
#print axioms tree_iff_line
#print axioms line_consistency
#print axioms line_independent

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants.toList do
    if (name.toString.splitOn ".").contains "InfinitaryCombinatorics" ||
        name == `YesMetaZFC.Model.Forcing.Internal.meet_family_l then
      count := count + 1
      if info.isTheorem then thms := thms + 1
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  unless thms > 0 do throwError "No local theorems found"
  logInfo m!"Audited {count} Suslin declarations including {thms} theorem constants"
