import Checks.Names.CHBracket
import JensenMorassTwoNames
import JensenPrincipleNames

/-! 根审计的必备声明名。清单模块不导入数学结果，局部审计可以按前缀取相应部分。 -/

namespace Checks.Names

def required : Array Lean.Name :=
  morassTwoBridge ++
  principleBridge ++
  jointPrinciples ++
  bracket

end Checks.Names
