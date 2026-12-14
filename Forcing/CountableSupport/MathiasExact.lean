import SplittingUpper
import MathiasValues

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

theorem Unsplit.not_splitting {N : Structure.{u}} {w X} (h : Unsplit N w X) :
    ¬ SplittingFamily N w X := by
  intro family
  obtain_dep ⟨Y, sub, big, tail⟩ := h
  obtain_dep ⟨x, hx, split⟩ := family.2 Y sub big
  obtain_dep ⟨n, hn, side⟩ := tail x hx
  obtain_dep ⟨⟨a, ha, na, ax⟩, b, hb, nb, bx⟩ := split n hn
  exact side.elim (fun yes => bx (yes b hb nb)) (fun no => no a ha na ax)

namespace Mathias

variable {ω δ F K γ D V b : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U

/-- The three values are computed in the very same quotient, with the
same embedding of the ground and the same final cofinality. -/
theorem exact_bds {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) ∧
        LeastSize I ν (SplittingFamily (later) (e ω)) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, both⟩ := bounds Z hw it hc large hd hv gen
  obtain_dep ⟨_, j, check, _, _, _, lower⟩ := splitting_lower Z hw it hc large hd hv gen
  have eq : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (it.1.stages γ D V hd hv).base a
    exact qval_unique_l (check a s cs) (chk a s cs)
  subst j
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν cof
  obtain ⟨lo, hi⟩ := both ν cof
  obtain ⟨ub, dom⟩ := exact_bd ez nat cof.1 lo hi
  exact ⟨ub, dom, cof.1, splitting_upper ez nat cof.1.1 hi, fun μ lt X small fam =>
    Unsplit.not_splitting (lower ν μ X cof lt small fam.1) fam⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
