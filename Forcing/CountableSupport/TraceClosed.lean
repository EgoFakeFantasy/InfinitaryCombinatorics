import TraceBatch

/-! Simultaneous closure on a stationary set of stages in the final extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

open YesMetaZFC.SetTheory.Ideal

/-- Stationarily often, all requests from strictly earlier layers
have already been answered. The club may itself be new. -/
theorem close_layers (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal pairs γ) (regκ : M.IsRegularCardinal pairs κ)
    (lt : M.mem κ γ) (club : Oc_club_d γ W)
    (power : M.IsPowerSetOf P w)
    (small : ∀ a, M.mem a γ → ∃ Y, Layer_d M P w F I J a Y ∧ M.CardinalLessOrEqual pairs Y κ)
    (approx : Approximates M w κ γ F C G T A) (Q : M.Domain) :
    ∃ a, M.mem a W ∧ M.mem a γ ∧ Tall_d pairs w a ∧
      ∀ i, M.mem i κ → ∀ X, M.MemberSubset X w →
        (∃ α, M.mem α a ∧ AtStage_d M w F I J X α) → Answer_d M w F C G T A Q i X a := by
  have inf : M.IsInfiniteCardinal pairs w κ :=
    ⟨regκ.1,ZF.exists_inclusionInjection zf pairs (regκ.1.1.transitive.memberSubset wk)⟩
  let ρ := (((((((((((Definable.nilEnv w).push w).push κ).push F).push C).push G).push T).push A).push Q).push P).push I).push J
  let φ : BinarySchema 11 := {
    code := closedₛ batch_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel u v : φ.denote ρ u v ↔ Batch_d M w κ F C G T A Q P I J u v :=
    readₛ batch_sat_l M Z.1 ((ρ.push u).push v)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,hW,ha,tall,close⟩ := reflecting_schema Z hw wk reg regκ lt club φ ρ _ rel (by
    intro α hα
    obtain_dep ⟨Y,layer,cap⟩ := small α hα
    exact batch_bound Z hw inf reg lt power layer cap approx Q)
  refine ⟨a,hW,ha,tall,?_⟩
  rintro i hi X sub ⟨α,hα,code⟩
  obtain_dep ⟨β,hβ,ok⟩ := close α hα
  exact answer_later approx hβ ha (ok i hi X ((power X).mpr sub) code)

end RowTrace
end InfinitaryCombinatorics.CountableSupport
