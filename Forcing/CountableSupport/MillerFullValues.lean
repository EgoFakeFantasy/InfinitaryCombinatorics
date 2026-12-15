import MillerTrace
import MillerReapingValues

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω S R b δ F K γ D V B T : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Miller

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- In the length-ℵ₂ countable-support Miller extension over CH,
𝔟 = 𝔰 = 𝔯 = ℵ₁ and 𝔡 = 𝔠 = ℵ₂. The same check map identifies
both Hartogs successors and carries the ground splitting family. -/
theorem exact_values {κ P} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : iter) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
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
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, dom, reap, cont⟩ :=
    reaping_values Z enum onto hw one two power ch it hd hv gen
  obtain_dep ⟨_, j, cj, rows⟩ :=
    omega_split_all Z enum onto hw it (omega_split_power Z hw power) hd hv gen
  have unique : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (it.1.stages γ D V hd hv).base a
    exact qval_unique_l (cj a s cs) (chk a s cs)
  rw [unique] at rows
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  have cap : (later).CardinalLessOrEqual (pairing ez) (e P) (e κ) :=
    ⟨e g, image_injection_l e inj full hg.1⟩
  obtain_dep ⟨X, size, family⟩ := reap.2.1
  have split := (small_bsr ez nat first cap (OmegaSplit_d.splitting ez rows) size family).2.1
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, split, dom, reap, cont⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
