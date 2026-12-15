import RequestObstruction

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
set_predicate InitialBits_d / initialBits_m (V H p X k r) in M :=
  ⟪entry_sat_l(r, p, V) ∧ ∀ i ∈ k, i ∈ X → entry_sat_l(i, r, H)⟫

variable (M : Structure.{u}) in
set_predicate Undecided_d / undecided_m (ω A Y) in M :=
  ⟪Y ⊆ ω ∧ ∀ X ∈ A, ¬ monoSet_sat_l(Y, X)⟫

variable {ω A b δ F T γ D V H K p α : M.Domain}

theorem initial_graph (ω D V H p X : M.Domain) :
    ∃ E C, M.IsSetFunctionFromTo pairs E ω C ∧
      ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ InitialBits_d M V H p X k r := by
  let η := ((((Definable.nilEnv V).push V).push H).push p).push X
  let φ : BinarySchema 4 := {
    code := closedₛ initialBits_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  exact request_graph Z φ η ω D _ (fun k r =>
    readₛ initialBits_sat_l M Z.1 ((η.push k).push r) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest)

/-- One ground set on the stable side, with an internal invariant
that can be advanced past every requested bound. -/
def BaseSteps (ω A b F T γ D V : M.Domain) : Prop :=
  ∀ H K p α, Bits M ω D V H K → M.mem p D → M.mem α γ →
    Stable Z ω A b F T γ D V H p α →
    ∃ X, M.mem X A ∧ ∀ E C, M.IsSetFunctionFromTo pairs E ω C →
      (∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ InitialBits_d M V H p X k r) →
      Serial Z ω b F T γ D V E

theorem realize_bits {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (step : BaseSteps Z ω A b F T γ D V)
    (bits : Bits M ω D V H K) (hp : M.mem p D) (ha : M.mem α γ)
    (stable : Stable Z ω A b F T γ D V H p α) :
    ∃ U X, Generic_d M D V D U ∧ U p ∧ M.mem X A ∧
      ∀ i, M.mem i ω → M.mem i X → ∃ r, U r ∧ Entry_d M i r H := by
  obtain_dep ⟨X, xa, run⟩ := step H K p α bits hp ha stable
  obtain_dep ⟨E, C, fn, tasks⟩ := initial_graph Z ω D V H p X
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨G, g, gp, hits⟩ := generic_requests Z hw rule it lim hd hv enum onto hp ho
    (fun Y r oy ry => ((tasks o Y oy r).mp ry).2.1) (run E C fn tasks)
  refine ⟨G, X, g, gp, xa, fun i hi ix => ?_⟩
  obtain_dep ⟨k, ik, hk⟩ := hw.1.2 i hi
  obtain_dep ⟨S, r, ks, gr, rs⟩ := hits k hk
  exact ⟨r, gr, ((tasks k S ks r).mp rs).2.2 i ik.predecessor_mem ix⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
