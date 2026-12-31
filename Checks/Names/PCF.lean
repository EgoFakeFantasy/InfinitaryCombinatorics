/-! 以下只登记声明名。验收入口逐名检查存在性，独立执行公理检查。 -/

namespace Checks.Names

def pcf : Array Lean.Name :=
  #[
    `TailScale.good_of_approachability,
    `TailScale.stationary_bad_of_transfer,
    `TailScale.bad_of_transfer,
    `Good.cof_bound,
    `badAt_of_small_factors,
    `bad_iff_stationary,
    `sandwich,
    `Good.transfer,
    `TailScale.agree_club,
    `TailScale.exclusion,
    `TailScale.good_stationary,
    `Factors.directed,
    `Factors.scale_of_small_product,
    `Factors.product_bound,
    `Factors.veryGood_of_gch_square,
    `Factors.bad_of_gch_transfer,
    `TailScale.follow,
    `Follows.veryGoodAt,
    `TailScale.veryGood_of_square,
    `VeryGoodScale.good,
    `TailScale.good_of_weakSquare,
    `TailScale.bad_not_weakSquare,
    `byRank_cut,
    `code_cuts,
    `approachability_of_thin,
    `stationary_drop_guess,
    `approachability_normal,
    `approachability_complete,
    `approachability_iff_improper
  ].map (`InfinitaryCombinatorics.PCF ++ ·)

end Checks.Names
