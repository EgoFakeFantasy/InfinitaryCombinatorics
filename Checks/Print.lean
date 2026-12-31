import Lean.Elab.Print
import Lean.Elab.Command

/-! 在独立验收入口中逐条执行 Lean 自带的公理打印命令。 -/

namespace Checks
open Lean Elab Command

/-- 清单只存全名。先查环境再调用原命令，避免局部同名或缺项被忽略。 -/
def printAxioms (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for name in names do
    unless env.contains name do
      throwError "Required declaration missing: {name}"
    let id := mkIdent (`_root_ ++ name)
    elabPrintAxioms (← `(#print axioms $id:ident))

end Checks
