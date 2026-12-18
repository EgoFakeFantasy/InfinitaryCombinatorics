import LaverLiftedClub

/-! One name witnessing masterhood and protection of all real tables. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable (M : Structure.{u}) in
set_predicate AllCharts_d / allCharts_m (ω A N X q) in M :=
  ⟪∀ K, (∀ H ∈ K, H ∈ N ∧ Laver.chart_sat_l(ω,A,H)) → Laver.guard_sat_l(ω,A,K,X,q)⟫

noncomputable def guardedEnv (w x A T μ u' : M.Domain) : Env M 6 :=
  (((((⟨fun _ => w,fun _ => w⟩ : Env M 1).push x).push A).push T).push μ).push u'

private noncomputable def lowerArgs : Fin 5 → Definitional.Term 7 :=
  Fin.cases .newest (Fin.cases (.bound 1) (Fin.cases (.bound 2)
    (Fin.cases (.bound 3) (fun _ => .bound 4))))

/-- Keep the original YesMetaZFC master formula as the first
conjunct. One witness must satisfy both conjuncts. -/
noncomputable def guardedSchema : UnarySchema 6 := {
  code := closedₛ[by
    refine ⟨?_,allCharts_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed lowerArgs
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) _).mpr
      mstr_lower_s.code.closed]
    .conj (mstr_lower_s.code.erase.bind lowerArgs)
      (allCharts_m (.bound 6) (.bound 4) (.bound 2) (.bound 5) .newest) }

noncomputable def existsGuarded : Formula 1 6 :=
  .existsE (.conj (.mem .newest (Definitional.Term.bound (3 : Fin 6)).weaken) guardedSchema.code.erase)

include Z in
theoremₛ guarded_read (η : Env M 7) :
    Formula.satisfies η guardedSchema.code.erase ↔
      (Below_d M (η.bound 4) (η.bound 3) (η.bound 4) (η.bound 0) (η.bound 1) ∧
        Mstr_d M (η.bound 4) (η.bound 3) (η.bound 4) (η.bound 2) (η.bound 0)) ∧
      AllCharts_d M (η.bound 6) (η.bound 4) (η.bound 2) (η.bound 5) (η.bound 0) := by
  simp only [guardedSchema,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_bind,
    mstr_lower_sat_l Z.1,allCharts_sat_l M Z.1]
  exact Iff.rfl

include Z in
theoremₛ guarded_lower {μ} (force : Forces_d M B R B guardedSchema.code.erase
    ((guardedEnv w a A T μ u').push s) m) :
    Rel_force_d M B R B T m s u' ∧ Forces_d M B R B mstr_body_m (mstr_env_l A T μ s) m := by
  apply force_mstr_lower_l Z.1
  let η := (guardedEnv w a A T μ u').push s
  have left := (forces_conj_l _ _ η m).mp force
  have lower := (forces_bind_l Z.1 mstr_lower_s.code.erase lowerArgs η m).mp left.1
  exact (forces_env_l Z.1 mstr_lower_s.code.erase mstr_lower_s.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) m).mp lower

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
