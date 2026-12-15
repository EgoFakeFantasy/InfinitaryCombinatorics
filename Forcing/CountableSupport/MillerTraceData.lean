import TraceSuccessor
import TracePreservation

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

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
variable {χ I κ P : M.Domain}

variable {δ F G w v τ K u' c : M.Domain} {ρ : Env M 0}

variable (hE : Extensional M) (ψ : BinarySchema (0+4)) in
set_predicate StepCode_d / stepCode_m (ρ:assign[0] F G b β y) in M using hE, ψ :=
  ⟪∃ α B R D V A T t L C S p, Formula.satisfies_isSuccessor_iff(β, α) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧ entry_sat_l(β, D, F) ∧ entry_sat_l(β, V, G) ∧
    binary_pred_sat_l(consₛ(A, consₛ(b, consₛ(R, consₛ(B, ρ)))), T, t) ∧
    name_pool_sat_l(B, A, t, L) ∧ two_step_sat_l(B, R, B, b, A, T, L, C, S) ∧
    row_repr_sat_l(α, t, C, S, D, V) ∧ kpair_sat_l(y, A, p) ∧ kpair_sat_l(p, t, C)⟫

def Presentation (ψ : BinarySchema 4) (ρ : Env M 0) (F G b β y : M.Domain) : Prop :=
  ∃ α B R D V A T t L C S p, M.SuccessorOf β α ∧
    Entry_d M α B F ∧ Entry_d M α R G ∧ Entry_d M β D F ∧ Entry_d M β V G ∧
    names ψ ρ B R b A T t ∧ Name_pool_d M B A t L ∧ Two_step_d M B R B b A T L C S ∧
    Row_repr_d M α t C S D V ∧ KPair_d M y A p ∧ KPair_d M p t C

/-- Uniformize exactly on the set of stages having a presentation.
There is no demand for a successor code at zero or at any limit. -/
theorem step_selector (ψ : BinarySchema 4) (ρ : Env M 0) (δ F G b : M.Domain) :
    ∃ f, M.IsSetFunction pairs f ∧ ∀ β, M.mem β δ → (∃ y, Presentation ψ ρ F G b β y) →
      ∃ y, Entry_d M β y f ∧ Presentation ψ ρ F G b β y := by
  let η := ((ρ.push F).push G).push b
  let φ : BinarySchema 3 := {
    code := closedₛ[by exact stepCode_m_freeClosed _ _ _ _ _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl]
      stepCode_m ψ Fin.elim0 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law β y : φ.denote η β y ↔ Presentation ψ ρ F G b β y := by
    simp only [φ, schema_eval, stepCode_sat_l Z.1, StepCode_d, Presentation, names]
    refine exists_congr fun α => exists_congr fun B => exists_congr fun R =>
      exists_congr fun D => exists_congr fun V => exists_congr fun A => exists_congr fun T =>
      exists_congr fun t => exists_congr fun L => exists_congr fun C => exists_congr fun S =>
      exists_congr fun p => ?_
    rw [← row_rule_env_cons_l ρ B R b A]
    have empty : ρ.bound = (fun i => (Fin.elim0 i : Definitional.Term 5).eval ((η.push β).push y)) := funext (fun i => Fin.elim0 i)
    rw [empty]
    rfl
  let θ : UnarySchema 3 := { code := closedₛ[φ.code.closed] .existsE φ.code.erase }
  obtain_dep ⟨X, sep⟩ := ZF.separation_exists_d zf θ η δ
  have dom β : M.mem β X ↔ M.mem β δ ∧ ∃ y, Presentation ψ ρ F G b β y := by
    apply (sep β).trans
    apply and_congr Iff.rfl
    simpa only [θ, schema_eval, Formula.satisfies_exists_iff] using (exists_congr (law β))
  obtain_dep ⟨f, hf, total⟩ := select_class Z φ η _ law X (fun i hi => ((dom i).mp hi).2)
  exact ⟨f, hf, fun β hβ h => total β ((dom β).mpr ⟨hβ, h⟩)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
