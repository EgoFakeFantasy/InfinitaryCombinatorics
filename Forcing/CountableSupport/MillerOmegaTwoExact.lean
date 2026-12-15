import MillerArbitraryGround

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

/-- Identify the cardinals from the forced sentence with the images
of the two ground Hartogs successors, for an arbitrary ZFC ground. -/
theorem omega_two_exact {κ P}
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
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, second, reg, dom, cont⟩ :=
    omega_two Z hw one two power ch it hd hv gen
  have model := Values.miller_values Z (ω := ω) (κ := κ) (P := P)
    ⟨hw, one, two, power, ch⟩ it hd hv gen
  have sat := model.2 _ (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at sat
  obtain_dep ⟨w, k, g, _, base, ub, sp, _, rp⟩ :=
    (Values.millerValues_sat_l (pairing ez) ez.1 (Definable.nilEnv (M := later) (e ω))).mp
      (sat (fun _ => e ω))
  have eq := ez.1.eq_of_same_members w (e ω) (fun i => ⟨base.1.2 _ nat.1 i, nat.2 _ base.1.1 i⟩)
  subst w
  have unique {a x y} (h : (later).IsHartogsNumber (pairing ez) x a)
      (j : (later).IsHartogsNumber (pairing ez) y a) : x = y := by
    apply ez.1.eq_of_same_members
    intro i
    exact ⟨fun hi => (j.2 i (h.1.mem hi)).mpr ((h.2 i (h.1.mem hi)).mp hi),
      fun hi => (h.2 i (j.1.mem hi)).mpr ((j.2 i (j.1.mem hi)).mp hi)⟩
  have eq' := unique (x := k) base.2.1 first
  subst k
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, sp, dom, rp, cont⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
