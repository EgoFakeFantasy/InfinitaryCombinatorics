import DominatingRows
import LaverDomination
import Density
import ValueSentences

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Laver

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop} {ρ : Env M 0}
local_alias "later" => extension_l M zf D V D U

theoremₛ dominate_prefix (hw : M.IsOmega ω)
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
  obtain_dep ⟨w, wn, pos⟩ := (TreeFactor.formula_iff h.zfc test η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d, fn, bound⟩ := dominates h.zfc ez wn pos j h.injective h.full sub g
  exact ⟨d, fn, fun y hy => bound y (reflect_graph h.zfc ez j h.injective h.full hy)⟩

/-- Every smaller family has a strict eventual upper bound. A family of
size at most the final cofinality strictly dominates every function. -/
theoremₛ bounds {cf} (hw : M.IsOmega ω)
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
theoremₛ exact_values {cf} (hw : M.IsOmega ω)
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


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Terminal_d / terminal_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧
    Values.unbLeast_sat_l(w,c) ∧ Values.domLeast_sat_l(w,c)⟫

noncomputable def terminal : Sentence := ⟨terminal_m,terminal_m_freeClosed⟩

/-- At the second uncountable cardinal, CH bounds all strict prefixes.
The dominating number supplies the matching continuum lower bound. -/
theoremₛ terminal_generic {κ P} (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (η : Env (later) 0) : Formula.satisfies η terminal_m := by
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain ⟨wk,kg,_,_,gr⟩ := successor_facts Z hw one two
  obtain_dep ⟨ez,e,chk,full,inj,nat,values⟩ :=
    exact_values Z hw it gr (two.1.transitive κ kg ω wk) hd hv gen
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  have density := prefix_density Z hw one two power ch presentation.projections realSized sepFactor it
  obtain_dep ⟨o,t,reg,Q,py,cap⟩ :=
    two_model Z hw one two power ch rule pr it density hd hv gen ez e chk full inj nat
  obtain ⟨ub,dom⟩ := values _ reg
  have dc := exact_dc ez nat py reg.1 (fun μ X lt => dom.2.2 μ lt X) cap
  exact (terminal_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,⟨nat,o,t,py,dc.2⟩,ub,dom⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
