import MillerIterationValues
import BaseSerial
import SplitSerial

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Miller

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- Conditional calculation for an externally countable ground.
Both hypotheses concern construction of definable, serial systems
of states at strict cuts. The limit preservation arguments and the
final computation use those systems via actual internal fusion. -/
theorem values_of_serial_steps {κ P} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : iter) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (split : ∀ i B R, Entry_d M i B F → Entry_d M i R K → M.mem i γ → M.IsCofinality pairs ω i →
      RowQuotient.SplitSteps Z ω P b F K i B R)
    (base : ∀ X, M.MemberSubset X P → PBase_d pairs ω X →
      ∀ i B R, Entry_d M i B F → Entry_d M i R K → M.mem i γ → M.IsCofinality pairs ω i →
        RowQuotient.BaseSteps Z ω X b F K i B R) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      LeastSize I (e κ) (UnboundedFamily I (e ω)) ∧
      LeastSize I (e κ) (SplittingFamily (later) (e ω)) ∧
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      LeastSize I (e κ) (ReapingFamily (later) (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  obtain ⟨rule, _⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  apply values_of_countable_steps Z hw one two power ch it hd hv gen
  · rintro i B R hb hr ⟨hi, cf⟩ G g _
    obtain_dep ⟨_, cofinal⟩ := cf.hasCofinalSequence
    exact RowQuotient.split_of_serial Z hw rule it cofinal.isLimitOrdinal hb hr enum onto
      (fun X hx => (power X).mp hx) (split i B R hb hr hi cf) g
  intro X sub family i B R hb hr hi cf G g _
  obtain_dep ⟨_, cofinal⟩ := cf.hasCofinalSequence
  exact RowQuotient.decisions_of_serial Z hw rule it cofinal.isLimitOrdinal hb hr enum onto
    (fun Y hy => (family.1 Y hy).1) (base X sub family i B R hb hr hi cf) g

end Miller

end InfinitaryCombinatorics.CountableSupport
