/-! 以下只登记声明名。验收入口逐名检查存在性，独立执行公理检查。 -/

namespace Checks.Names

def papers : Array Lean.Name :=
  #[
    `Classics.Guzman.plus_ramsey_mad,
    `Classics.Guzman.extend_countable,
    `Classics.Guzman.in_tall_ideal,
    `Classics.Guzman.simultaneous_separation,
    `Classics.Psi.mad_iff_open_cluster,
    `Classics.Psi.tbe_open_iff
  ].map (`InfinitaryCombinatorics.Formalizations ++ ·)

end Checks.Names
