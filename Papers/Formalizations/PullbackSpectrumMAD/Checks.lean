import Formalizations.PullbackSpectrumMAD.Endpoints
import Lean

/-! Kernel checks for the exact article endpoints and every new declaration. -/

#check PullbackSpectrumMAD.fixed_b_KB
#check PullbackSpectrumMAD.spectrum_iff_allIndexS
#check PullbackSpectrumMAD.woodin_lower_interface
#check PullbackSpectrumMAD.chang_no_spectrum
#check PullbackSpectrumMAD.separatedAt_iff_cofinalADS
#check PullbackSpectrumMAD.cofinal_ADS_receiver
#check PullbackSpectrumMAD.spectrum_from_coordinate_tests
#check PullbackSpectrumMAD.SpectrumWitness.coordinate_return
#check PullbackSpectrumMAD.SpectrumWitness.coordinate_return_uniform
#check PullbackSpectrumMAD.SpectrumWitness.not_weakTight_at_jump
#check PullbackSpectrumMAD.SpectrumWitness.no_positive_powers_at_jump
#check PullbackSpectrumMAD.standard_support_wellFounded
#check PullbackSpectrumMAD.indexS_of_stage_support
#check PullbackSpectrumMAD.stage_profile_max

#print axioms PullbackSpectrumMAD.innerData_exists
#print axioms PullbackSpectrumMAD.InnerData.glued_support
#print axioms PullbackSpectrumMAD.outerData_exists
#print axioms PullbackSpectrumMAD.OuterData.f_support
#print axioms PullbackSpectrumMAD.OuterData.designated_label
#print axioms PullbackSpectrumMAD.OuterData.profile_upper
#print axioms PullbackSpectrumMAD.OuterData.profile_maxima
#print axioms PullbackSpectrumMAD.spectrum_of_table
#print axioms PullbackSpectrumMAD.fixed_b_KB
#print axioms PullbackSpectrumMAD.spectrum_iff_allIndexS
#print axioms PullbackSpectrumMAD.woodin_lower_interface
#print axioms PullbackSpectrumMAD.chang_no_spectrum
#print axioms PullbackSpectrumMAD.separatedAt_iff_cofinalADS
#print axioms PullbackSpectrumMAD.cofinal_ADS_receiver
#print axioms PullbackSpectrumMAD.spectrum_from_coordinate_tests
#print axioms PullbackSpectrumMAD.SpectrumWitness.coordinate_return
#print axioms PullbackSpectrumMAD.SpectrumWitness.coordinate_return_uniform
#print axioms PullbackSpectrumMAD.SpectrumWitness.not_weakTight_at_jump
#print axioms PullbackSpectrumMAD.SpectrumWitness.no_positive_powers_at_jump
#print axioms PullbackSpectrumMAD.indexS_alephOmega_iff_not_compression
#print axioms PullbackSpectrumMAD.standard_support_wellFounded
#print axioms PullbackSpectrumMAD.indexS_of_stage_support
#print axioms PullbackSpectrumMAD.stage_profile_max

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if name.toString.splitOn "." |>.contains "PullbackSpectrumMAD" then
      declarations := declarations + 1
      if info.isTheorem then
        theorems := theorems + 1
      let deps ← collectAxioms name
      for dep in deps do
        unless permitted.contains dep do
          throwError "Unexpected dependency {dep} in {name}"
  unless theorems > 0 do
    throwError "No PullbackSpectrumMAD theorems found"
  logInfo m!"Pullback spectrum kernel audit passed: {declarations} declarations, {theorems} theorem constants."
