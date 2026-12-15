import RequestFusion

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

variable {ω b δ F T γ D V A N E : M.Domain}

def requestEnv {m} (η : Env M m) (F T b D V N A E : M.Domain) : Env M (m+8) :=
  (((((((η.push E).push A).push N).push V).push D).push b).push T).push F

/-- Construct the thread internally from a definable invariant and
one-step extension. An external recursion through standard naturals
would not cover all the requests of a nonstandard model. -/
theorem fuse_serial {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (cof : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ)
    {m} (η : Env M m) (θ : BinarySchema (m+8)) (good : M.Domain → M.Domain → Prop)
    (law : ∀ i x, θ.denote (requestEnv η F T b D V N A E) i x ↔ good i x)
    (state : ∀ i x, good i x → Row_pr_thread_d pairs F T b D N A i x)
    {x₀} (initial : good b x₀)
    (step : ∀ i j x, M.mem i ω → M.SuccessorOf j i → good i x →
      ∃ y, good j y ∧ Row_pr_advance_d pairs F T b D V N A E i x y) :
    ∃ q, M.mem q D ∧
      (∀ α p τ, Entry_d M b α A → KPair_d M x₀ p τ → M.IsRestrictionOf pairs p q α) ∧
      ∀ U, Generic_d M D V D U → U q → ∀ i, M.mem i ω →
        ∃ W r, Entry_d M i W E ∧ U r ∧ M.mem r W := by
  let ξ := requestEnv η F T b D V N A E
  let ψ : UnarySchema (m+8+2) := {
    code := closedₛ row_pr_advance_m (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 2) (.bound 1) .newest }
  have move i x y : ψ.denote ((ξ.push i).push x) y ↔ Row_pr_advance_d pairs F T b D V N A E i x y :=
    readₛ row_pr_advance_sat_l pairs Z.1 _ _ _ _ _ _ _ _ _ _ _ _
  obtain_dep ⟨X, Q, seq, start, valid, adv⟩ := ZFC.class_indexed_choice_l pairs Z θ ψ ξ
    hw it.1.empty ((law b x₀).mpr initial) (by
      intro i j x hi ij ok
      obtain_dep ⟨y, hy, mv⟩ := step i j x hi ij ((law i x).mp ok)
      exact ⟨y, (law j y).mpr hy, (move i x y).mpr mv⟩)
  obtain_dep ⟨q, hq, pre, meets⟩ := fuse_requests Z hw rule it lim hd hv cof seq
    (fun i x h => state i x ((law i x).mp (valid i x h)))
    (fun i j x y ij ix jy => (move i x y).mp (adv i j x y ij ix jy))
  exact ⟨q, hq, fun α p τ => pre b x₀ α p τ start, meets⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
