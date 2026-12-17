import DenseCodes

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω γ δ F K b D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- A density estimate concerns the actual order modulo refinement.
The carrier itself may contain many different names for the same value. -/
def PrefixDensity (I : kpair_convention_l.Interpretation M) (γ F K κ : M.Domain) : Prop :=
  ∀ α B R, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
    ∃ E, M.MemberSubset E B ∧ M.CardinalLessOrEqual I E κ ∧
      ∀ p, M.mem p B → ∃ q, Below_d M B R B q p ∧ M.mem q E

theorem prefix_bound_of_proper {κ P} (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b)
    (properAt : ∀ i B R, Entry_d M i B F → Entry_d M i R K → Proper_d pairs ω B R B)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf pairs κ P)
    (inf : M.IsInfiniteCardinal pairs ω κ) (density : PrefixDensity pairs γ F K κ)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {ν} (small : (later).CardinalLessOrEqual (pairing ez) (e κ) ν) :
    PrefixBound Z ez γ F K ν := by
  intro α B R ha hb hr j h N w Y wn py
  obtain_dep ⟨E, _, size, dense⟩ := density α B R ha hb hr
  have st := sys.stages α B R hb hr
  have proper := properAt α B R hb hr
  obtain_dep ⟨p, hp⟩ := h.generic.inhabited
  have base := h.generic.upward p b hp st.base (st.top p (h.generic.proper p hp).1)
  obtain_dep ⟨i, check, full, inj⟩ := check_map_l st.order zf h.generic base
  have zn := ZFC.models_zf_l h.zfc
  have nat := image_omega_l (hEN := zn.1) i inj full zf
    (internal_foundation_l st.order zf h.generic) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zn) T (i ω))
  have same := zn.1.eq_of_same_members w (i ω)
    (fun x => ⟨wn.2 _ nat.1 x, nat.2 _ wn.1 x⟩)
  subst w
  obtain_dep ⟨g, hg⟩ := proper_continuum Z hw power card inf size dense st.order proper
    h.generic base h.zfc i check full inj nat py
  obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base κ
  have eq := qval_unique_l (h.names _ _ (check κ s cs)) (chk κ s cs)
  have into := image_injection_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    j h.injective h.full hg
  rw [eq] at into
  obtain_dep ⟨l, hl⟩ := small
  exact ZF.exists_compositionInjection (ZFC.models_zf_l ez) (pairing ez) into hl

theorem prefix_bound_of_density {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {κ P}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf pairs κ P)
    (inf : M.IsInfiniteCardinal pairs ω κ) (density : PrefixDensity pairs γ F K κ)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {ν} (small : (later).CardinalLessOrEqual (pairing ez) (e κ) ν) :
    PrefixBound Z ez γ F K ν :=
  prefix_bound_of_proper Z hw it.1 (row_iteration_proper_l Z hw rule pr it)
    power card inf density ez e chk small

namespace Miller

theorem values_of_density {cf κ P₀} {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (power : M.IsPowerSetOf P₀ ω) (card : M.IsCardinalOf pairs κ P₀)
    (inf : M.IsInfiniteCardinal pairs ω κ) (density : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      ∀ ν P, (later).IsCofinality I ν (e γ) → (later).IsPowerSetOf P (e ω) →
        (later).CardinalLessOrEqual I (e ω) ν → (later).CardinalLessOrEqual I (e γ) ν →
        (later).CardinalLessOrEqual I (e κ) ν →
        LeastSize I ν (DominatingFamily I (e ω)) ∧ (later).IsCardinalOf I ν P := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ := continuum_criterion Z hw it hc large hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν P cof py natle len small
  exact (values ν P cof py natle len).mpr
    (prefix_bound_of_density Z hw rule pr it power card inf density ez e chk small)

end Miller

namespace Mathias

theorem values_of_density {cf κ P₀} {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (power : M.IsPowerSetOf P₀ ω) (card : M.IsCardinalOf pairs κ P₀)
    (inf : M.IsInfiniteCardinal pairs ω κ) (density : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      ∀ ν P, (later).IsCofinality I ν (e γ) → (later).IsPowerSetOf P (e ω) →
        (later).CardinalLessOrEqual I (e ω) ν → (later).CardinalLessOrEqual I (e γ) ν →
        (later).CardinalLessOrEqual I (e κ) ν →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (SplittingFamily (later) (e ω)) ∧
          LeastSize I ν (DominatingFamily I (e ω)) ∧ (later).IsCardinalOf I ν P := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ := continuum_criterion Z hw it hc large hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν P cof py natle len small
  exact (values ν P cof py natle len).mpr
    (prefix_bound_of_density Z hw rule pr it power card inf density ez e chk small)

end Mathias

end InfinitaryCombinatorics.CountableSupport
