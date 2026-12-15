import MillerAllBases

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

/-- Exact b, r, d and continuum in the long Miller model over CH.
The enumeration is external. Both Hartogs successors are internal. -/
theorem reaping_values {κ P} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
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
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      LeastSize I (e κ) (ReapingFamily (later) (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, second, reg, dom, cont⟩ :=
    omega_two Z hw one two power ch it hd hv gen
  obtain_dep ⟨X, sub, base⟩ := PPoint.of_ch Z hw one power ch
  obtain_dep ⟨_, j, cj, kept⟩ := pbase_all Z enum onto hw it base hd hv gen
  have unique : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (it.1.stages γ D V hd hv).base a
    exact qval_unique_l (cj a s cs) (chk a s cs)
  rw [unique] at kept
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨h, hh⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨k, hk⟩ := ZF.exists_compositionInjection zf pairs hh hg.1
  have size : (later).CardinalLessOrEqual (pairing ez) (e X) (e κ) :=
    ⟨e k, image_injection_l e inj full hk⟩
  obtain ⟨ub, rp⟩ := small_br ez nat first size (PBase_d.reaping ez nat kept)
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, dom, rp, cont⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
