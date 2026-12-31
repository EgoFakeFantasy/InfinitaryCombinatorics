import Checks.Names.CHBracket
import Checks.Names.Constructible
import Checks.Names.Forcing
import Checks.Names.Ideals
import Checks.Names.MAD
import Checks.Names.PCF
import Checks.Names.Papers
import Checks.Names.Principles
import Checks.Names.RandomColumn
import Checks.Names.RandomExtension
import Checks.Names.Sh805Laws
import Checks.Names.Sh805Spectra
import Checks.Names.UniversalNull
import JensenMorassTwoNames
import JensenPrincipleNames

/-! 根审计的必备声明名。清单模块不导入数学结果，局部审计可以按前缀取相应部分。 -/

namespace Checks.Names

def required : Array Lean.Name :=
  katetovMaximalMAD ++
  meetingMAD ++
  morassTwoBridge ++
  principleBridge ++
  jointPrinciples ++
  bracket ++
  nullModels ++
  randomColumns ++
  randomExtensions ++
  nullTransfer ++
  constructible ++
  constructibleBridge ++
  principles ++
  pcf ++
  topology ++
  mad ++
  ideals ++
  forcing ++
  papers ++
  compatibility ++
  rowLaws ++
  rowSpectra ++
  covering

end Checks.Names
