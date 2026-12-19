import InfinitaryCombinatorics
import Lean

/-! Exercise the real default native import: declaration names inherited from R0 do not
make the historical modules or papers native dependencies. -/
open Set Cardinal InfinitaryCombinatorics

example {X : Type*} (A : Set (Set X)) (hA : A.Countable) :
    R0.FinIntersecting A := finIntersecting_of_countable A hA

example : ℵ₁ ≤ R0.splittingNumber := aleph_one_le_splittingNumber

#check InfinitaryCombinatorics.Invariants.pseudoIntersectionNumber_eq_towerNumber
#check InfinitaryCombinatorics.Invariants.Cichon.diagram
#check InfinitaryCombinatorics.PCF.progressive_maximum

open Lean Elab Command in
run_elab do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`Formalizations).isPrefixOf m || (`YesMetaZFC).isPrefixOf m ||
        (`R0).isPrefixOf m || (`InfinitaryCombinatorics.PCF.Sh805).isPrefixOf m ||
        (`InfinitaryCombinatorics.Forcing.Boolean).isPrefixOf m ||
        (`InfinitaryCombinatorics.Constructible).isPrefixOf m ||
        m == `InfinitaryCombinatorics.PCF then
      throwError "Optional module in the native import closure: {m}"
  logInfo "Base import isolation passed"
