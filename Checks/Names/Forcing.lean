/-! 以下只登记声明名。验收入口逐名检查存在性，独立执行公理检查。 -/

namespace Checks.Names

def forcing : Array Lean.Name :=
  #[
    `Random.hitTests_positive,
    `Random.meetValue_of_hitTests,
    `Random.simultaneous_small,
    `Random.no_orthogonal,
    `Random.tight_of_ss,
    `Random.mad_below_of_ss,
    `Random.preserves_mad,
    `Random.ground_mad_of_ss,
    `Cohen.preserves_ss_mad,
    `MadMathias.centered,
    `MadMathias.sigmaCentered,
    `MadMathias.ccc,
    `MadMathias.avoid,
    `MadMathias.normalize,
    `MadMathias.take_point,
    `MadMathias.decides,
    `MadMathias.possible,
    `MadMathias.supported,
    `MadMathias.image_possible,
    `MadMathias.image_id,
    `MadMathias.image_finite,
    `MadMathias.image_frequent
  ].map (`InfinitaryCombinatorics.Forcing ++ ·)

end Checks.Names
