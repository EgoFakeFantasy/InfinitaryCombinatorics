import Formalizations.FIMAD.SetTheorySentence

/-! Semantics of the actual pure first-order translation. This connects
the project's depth-indexed formulas to the public YesMetaZFC proof kernel. -/

set_option autoImplicit false

namespace InfinitaryCombinatorics.Formalizations.FIMAD.Internal
namespace FirstOrderBridge
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project
universe u

open FirstOrderSemantics

noncomputable abbrev toFirstOrder := model_l.{u}

noncomputable abbrev restrict := @projectEnv.{u}

abbrev restrict_push := @projectEnv_push.{u}

abbrev eval_term := @term_correct.{u}

abbrev satisfies_formula := @formula_correct.{u}

/-- The bound and free contexts are empty by construction. -/
theorem satisfies_fimad_sentence {M : SetTheory.Structure.{u}} (hExt : Extensional M)
    (env : Logic.FirstOrder.Env (toFirstOrder M) [] []) :
    Logic.FirstOrder.Formula.satisfies env (fo_sentence Syntax.sentence) ↔
      ExistsFIMAD M.mem := by
  rw [Logic.FirstOrder.Env.empty_unique env]
  exact Syntax.sentence_is_firstOrder (N := toFirstOrder M) hExt

end FirstOrderBridge
end InfinitaryCombinatorics.Formalizations.FIMAD.Internal
