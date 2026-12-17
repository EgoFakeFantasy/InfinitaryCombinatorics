import DominatingRows
import MathiasSplitting

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U

theorem dominate_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
      (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g := by
  intro I
  obtain_dep ⟨η, sat, H, sub, g⟩ := factor_after Z hw presentation.projections.toOrdered
    it lim ha hb hr hd hv gen h
  obtain_dep ⟨w, wn, pos⟩ := (formula_iff h.zfc η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d, fn, bound⟩ := dominates h.zfc ez wn pos j h.injective h.full nat sub g
  exact ⟨d, fn, fun y hy => bound y (reflect_graph h.zfc ez j h.injective h.full hy)⟩

/-- Every smaller family has a strict eventual upper bound. A family of
size at most the final cofinality strictly dominates every function. -/
theorem bounds {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        SmallBounded (M := later) I (e ω) ν ∧ CofinalBounds (M := later) I (e ω) ν := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  refine bounds_of_dominating Z hw it.1 it.2.1
    (row_iteration_proper_l Z hw rule pr it γ D V hd hv) hc large hd hv gen ?_
  intro α B R ha hb hr ez j h v nat
  exact dominate_prefix Z hw it seq.isLimitOrdinal ha hb hr hd hv gen ez h nat

/-- In the internal extension, 𝔟 = 𝔡 = cf(γ). The cofinality is
computed in that extension and need not be assumed preserved. -/
theorem exact_values {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, both⟩ := bounds Z hw it hc large hd hv gen
  exact ⟨ez, e, chk, full, inj, nat, fun ν cof =>
    exact_bd ez nat cof.1 (both ν cof).1 (both ν cof).2⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
