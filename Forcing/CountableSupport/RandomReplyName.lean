import RandomToolSelector
import RandomInput

/-! The mixed suffix name is chosen once for all dense sets, the selected window and lifted randomness. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReplyKey_d / replyKey_m (a π X A T N s) in M using I :=
  ⟪∃ w D Q E J x, Six_d(a,w,D,Q,E,J,x) ∧ Reply_d(w,D,Q,E,J,π,A,T,N,x,X,s)⟫

noncomputable def replyEnv (c π θ A T μ u : M.Domain) : Env M 7 :=
  ((((((⟨fun _ => c,fun _ => c⟩ : Env M 1).push π).push θ).push A).push T).push μ).push u

private noncomputable def lowerArgs : Fin 5 → Definitional.Term 8 :=
  Fin.cases .newest (Fin.cases (.bound 1) (Fin.cases (.bound 2)
    (Fin.cases (.bound 3) (fun _ => .bound 4))))

/-- Keep the original YesMetaZFC master formula as the first
conjunct. One witness must satisfy both conjuncts. -/
noncomputable def replySchema : UnarySchema 7 := {
  code := closedₛ[by
    refine ⟨?_,replyKey_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl⟩
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed lowerArgs
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) _).mpr
      mstr_lower_s.code.closed]
    .conj (mstr_lower_s.code.erase.bind lowerArgs)
      (replyKey_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest) }

noncomputable def existsReply : Formula 1 7 :=
  .existsE (.conj (.mem .newest (Definitional.Term.bound (3 : Fin 7)).weaken) replySchema.code.erase)

theoremₛ reply_read (η : Env M 8) :
    Formula.satisfies η replySchema.code.erase ↔
      (Below_d M (η.bound 4) (η.bound 3) (η.bound 4) (η.bound 0) (η.bound 1) ∧
        Mstr_d M (η.bound 4) (η.bound 3) (η.bound 4) (η.bound 2) (η.bound 0)) ∧
      ReplyKey_d pairs (η.bound 7) (η.bound 6) (η.bound 5) (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 0) := by
  simp only [replySchema,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_bind,
    mstr_lower_sat_l Z.1,replyKey_sat_l pairs Z.1]
  exact Iff.rfl

include Z in
theoremₛ reply_lower {μ} (force : Forces_d M B R B replySchema.code.erase
    ((replyEnv c π θ A T μ u).push s) m) :
    Rel_force_d M B R B T m s u ∧ Forces_d M B R B mstr_body_m (mstr_env_l A T μ s) m := by
  apply force_mstr_lower_l Z.1
  let η := (replyEnv c π θ A T μ u).push s
  have left := (forces_conj_l _ _ η m).mp force
  have lower := (forces_bind_l Z.1 mstr_lower_s.code.erase lowerArgs η m).mp left.1
  exact (forces_env_l Z.1 mstr_lower_s.code.erase mstr_lower_s.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) m).mp lower

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
