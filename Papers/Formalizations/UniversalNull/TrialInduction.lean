import Formalizations.UniversalNull.TrialSplit
import Formalizations.UniversalNull.TrialSeed

/-! An error bound uniform in mesh and conditioning event for every
internally finite family. No enumeration by external natural numbers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh

theoremₛ charge_finite_trial (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Charge_d pairs w A R z f) (pan : Panel_d pairs A R z J F)
    (voters : ∀ a, M.mem a A → ∀ r, ent a r f → NonzeroValue_d M r →
      ∃ U, M.mem a U ∧ ∀ l, M.mem l w → ∀ j, KPair_d M j l U → M.mem j J ∧ ent j U F)
    (fe : fin E) : FitsTests_d pairs w A R J F f E := by
  let ρ := ((((((Definable.nilEnv w).push w).push A).push R).push J).push F).push f
  let φ : UnarySchema 6 := {
    code := closedₛ fitsTests_m (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read T : φ.denote ρ T ↔ FitsTests_d pairs w A R J F f T :=
    readₛ fitsTests_sat_l pairs Z.1 (ρ.push T) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read E).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ E fe
  · exact fun H empty => (read H).mpr (charge_seed_trial Z hw pr voters empty)
  intro T x L _ ih ins
  apply (read L).mpr
  obtain ⟨k,hk,test⟩ := (read T).mp ih
  by_cases hx : M.mem x A
  · let c : Mesh Z hw := ⟨k,hk⟩
    refine ⟨_,(c+c+(1+1)).mem,?_⟩
    intro m hm a ha
    obtain ⟨y,neg⟩ := alg.imp _ _ hx alg.bot_mem
    obtain ⟨d,l⟩ := alg.meet _ _ ha hx
    obtain ⟨e,r⟩ := alg.meet _ _ ha neg.1
    obtain ⟨D,hD⟩ := test _ hm _ l.1
    obtain ⟨U,hU⟩ := test _ hm _ r.1
    exact charge_combine_trials Z hw alg pr pan ⟨m,hm⟩ c ins ha hx neg l r hD hU
  refine ⟨k,hk,?_⟩
  intro m hm a ha
  obtain ⟨D,dj,fd,yes,h,law⟩ := test m hm a ha
  exact ⟨D,dj,fd,yes,h,fun b hb ba =>
    law b (((ins b).mp hb).resolve_right (fun e => hx (e ▸ ba))) ba⟩

theoremₛ finite_trial (hw : M.IsOmega w) (alg : BooleanZF.Boolean_d pairs A R z)
    (pr : Probability_d pairs w A R z f) (all : Copies_d pairs w A R z J F)
    (fe : fin E) : FitsTests_d pairs w A R J F f E :=
  charge_finite_trial Z hw alg (charge_of_price Z pr) all.1 (voters_of_price Z hw alg pr all) fe

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
