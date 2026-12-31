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

def jointPrinciples : Array Lean.Name :=
  #[
    `StrongGuessing.localStatement_derives,
    `StrongGuessing.statement_derives,
    `StrongGuessing.statement_in_L_derives,
    `StrongGuessing.Split.assemble,
    `StrongGuessing.singular_split,
    `StrongGuessing.regular_split,
    `StrongGuessing.of_square,
    `Morass.statement_derives,
    `Morass.statement_in_L_derives
  ].map (`InfinitaryCombinatorics.Jensen ++ ·)

def morassInternal : Array Lean.Name :=
  #[
    `statement_models,
    `Track_d.factor,
    `Network.branch,
    `Network.agreement,
    `Network.laws,
    `Network.sources,
    `Selection.dense,
    `Track_d.continuous,
    `Network.companion,
    `Selection.keep_cofinal,
    `Network.continuous,
    `Network.limits,
    `Network.system,
    `construct,
    `Approximates.imply,
    `Approximates.mark,
    `Approximates.finite,
    `Approximates.sample,
    `Approximates.one,
    `VisibleReduction_d.at_limit,
    `ExactCaps_d.at_limit,
    `CutReflection_d.at_limit,
    `LowerTests_d.at_limit,
    `Hull_d.at_limit,
    `SpanComparison_d.at_limit,
    `Horizon_d.at_limit,
    `LowerPoint_d.at_limit,
    `Branches_d.at_limit,
    `Crossing_d.lower_hit,
    `Selection.limit_hit,
    `Selection.last_hit,
    `Track_d.source,
    `Track_d.target,
    `Track_d.crossing,
    `Track_d.visit,
    `Track_d.end_pair,
    `Track_d.chart,
    `Track_d.prior,
    `Track_d.back,
    `Track_d.forward,
    `TraceType_d.value,
    `Track_d.classify,
    `Track_d.strict,
    `Track_d.single,
    `Track_d.restrict
  ].map (`InfinitaryCombinatorics.Jensen.Morass ++ ·)

end Checks.Names
