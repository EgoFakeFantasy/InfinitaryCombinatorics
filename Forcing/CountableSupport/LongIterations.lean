import Density

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω κ γ δ F K b P D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Miller

/-- Exact values in every generic extension at the ground second uncountable
cardinal. Only CH is assumed in addition to the iteration data. -/
theorem omega_two {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  exact omega_two_of_density Z hw one two power ch it
    (prefix_density Z hw one two power ch presentation.projections realSized sepFactor it) hd hv gen

end Miller

namespace Mathias

/-- Exact values in every generic extension at the ground second uncountable
cardinal. Only CH is assumed in addition to the iteration data. -/
theorem omega_two {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      LeastSize I (e γ) (UnboundedFamily I (e ω)) ∧
      LeastSize I (e γ) (SplittingFamily (later) (e ω)) ∧
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  exact omega_two_of_density Z hw one two power ch it
    (prefix_density Z hw one two power ch presentation.projections realSized sepFactor it) hd hv gen

end Mathias


end InfinitaryCombinatorics.CountableSupport
