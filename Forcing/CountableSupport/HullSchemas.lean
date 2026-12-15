import HullContext

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate FitPack_d / fitPack_m (t G W) in M :=
  ⟪∃ a ω F, triple_sat_l(t, a, ω, F) ∧
    ∃ A B C S D V H J p, context_sat_l(a, A, B, C, S, D, V, H, J, p) ∧
      fit_sat_l(ω, A, B, C, S, D, V, H, J, p, F, G, W)⟫

variable (M : Structure.{u}) in
set_predicate AnswerPack_d / answerPack_m (t G z) in M :=
  ⟪∃ a r, kpair_sat_l(t, a, r) ∧ ∃ W n L, triple_sat_l(r, W, n, L) ∧
    ∃ A B C S D V H J p, context_sat_l(a, A, B, C, S, D, V, H, J, p) ∧
      answerAt_sat_l(A, B, C, S, D, V, H, J, p, G, W, n, L, z)⟫

noncomputable def fitSchema : UnarySchema 2 := { code := closedₛ fitPack_m (.bound 2) (.bound 1) .newest }

noncomputable def answerSchema : UnarySchema 2 := { code := closedₛ answerPack_m (.bound 2) (.bound 1) .newest }

variable {a A B C S D V H J p ω F t W n L r : M.Domain}

theorem fit_law (ext : Extensional M) (ctx : Context_d M a A B C S D V H J p)
    (key : Triple_d M t a ω F) (G W : M.Domain) :
    fitSchema.denote (((Definable.nilEnv G).push t).push G) W ↔
      Fit_d M ω A B C S D V H J p F G W := by
  have law : fitSchema.denote (((Definable.nilEnv G).push t).push G) W ↔ FitPack_d M t G W :=
    by
      unfold fitSchema
      exact readₛ fitPack_sat_l M ext ((((Definable.nilEnv G).push t).push G).push W)
        (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_, fun fit => ⟨a, ω, F, key, A, B, C, S, D, V, H, J, p, ctx, fit⟩⟩
  rintro ⟨x, y, z, eq, _, _, _, _, _, _, _, _, _, h, fit⟩
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M key eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := context_coords ctx h
  exact fit

theorem answer_law (ext : Extensional M) (ctx : Context_d M a A B C S D V H J p)
    (key : KPair_d M t a r) (args : Triple_d M r W n L) (G z : M.Domain) :
    answerSchema.denote (((Definable.nilEnv G).push t).push G) z ↔
      AnswerAt_d M A B C S D V H J p G W n L z := by
  have law : answerSchema.denote (((Definable.nilEnv G).push t).push G) z ↔ AnswerPack_d M t G z :=
    by
      unfold answerSchema
      exact readₛ answerPack_sat_l M ext ((((Definable.nilEnv G).push t).push G).push z)
        (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_, fun ok => ⟨a, r, key, W, n, L, args, A, B, C, S, D, V, H, J, p, ctx, ok⟩⟩
  rintro ⟨x, y, eq, _, _, _, arg, _, _, _, _, _, _, _, _, _, h, ok⟩
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M key eq
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M args arg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := context_coords ctx h
  exact ok
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
