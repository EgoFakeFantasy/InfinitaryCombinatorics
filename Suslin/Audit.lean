import Suslin
import Lean

open InfinitaryCombinatorics.Suslin
#check ma_implies_sh
#check sh_consistent
#check not_derives_negSH

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants.toList do
    if (name.toString.splitOn ".").contains "InfinitaryCombinatorics" then
      count := count + 1
      if info.isTheorem then thms := thms + 1
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  unless thms > 0 do throwError "No local theorems found"
  logInfo m!"Audited {count} Suslin declarations including {thms} theorem constants"
