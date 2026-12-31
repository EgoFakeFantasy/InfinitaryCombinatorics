/-! 以下只登记声明名。验收入口逐名检查存在性，独立执行公理检查。 -/

namespace Checks.Names

def principleBridge : Array Lean.Name :=
  #[
    `Diamond.statement_derives,
    `Diamond.statement_in_L_derives,
    `DiamondPlus.statement_derives,
    `DiamondPlus.statement_in_L_derives,
    `DiamondPlus.starStatement_derives,
    `DiamondPlus.starStatement_in_L_derives,
    `Morass.Diagram_d.light_on
  ].map (`InfinitaryCombinatorics.Jensen ++ ·)

end Checks.Names
