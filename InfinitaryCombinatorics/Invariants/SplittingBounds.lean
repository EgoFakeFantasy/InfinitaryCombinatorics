import InfinitaryCombinatorics.Invariants.CountableSplitting

/-! Bounds on the splitting number. -/

namespace InfinitaryCombinatorics
open Cardinal Set

theorem aleph_one_le_splittingNumber : ℵ₁ ≤ R0.splittingNumber :=
  Cardinal.aleph_one_le_iff.mpr aleph0_lt_splittingNumber

theorem splittingNumber_le_continuum : R0.splittingNumber ≤ 2 ^ ℵ₀ := by
  have h := R0.splittingNumber_le R0.splitting_univ
  simpa using h

end InfinitaryCombinatorics
