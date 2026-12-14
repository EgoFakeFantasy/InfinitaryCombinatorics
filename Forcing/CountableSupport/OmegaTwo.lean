import HartogsPreservation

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

theorem successor_facts (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ) :
    M.mem ω κ ∧ M.mem κ γ ∧ M.IsInfiniteCardinal pairs ω κ ∧
      M.IsRegularCardinal pairs κ ∧ M.IsRegularCardinal pairs γ := by
  obtain_dep ⟨i, hi⟩ := ZF.exists_identityBijection zf pairs ω
  obtain_dep ⟨j, hj⟩ := ZF.exists_identityBijection zf pairs κ
  have lt := (one.2 ω (hw.isOrdinal kp)).mpr ⟨i, hi.1⟩
  have inf : M.IsInfiniteCardinal pairs ω κ :=
    ⟨one.isCardinal zf pairs, ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset lt)⟩
  exact ⟨lt, (two.2 κ one.1).mpr ⟨j, hj.1⟩, inf, ZFC.hartogs_regular_l pairs Z hw
    ⟨ZF.omega_cardinal_l pairs zf hw, i, hi.1⟩ one, ZFC.hartogs_regular_l pairs Z hw inf two⟩

/-- CH and a density bound on the strict prefixes suffice. This proves
preservation and the continuum upper bound, including the model's own
identification of both successor ordinals. -/
theorem two_model {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K) (density : PrefixDensity pairs γ F K κ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) :
    let I := pairing ez
    (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
    (later).IsRegularCardinal I (e γ) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).CardinalLessOrEqual I Q (e γ) := by
  intro I
  obtain ⟨wk, kg, inf, kr, gr⟩ := successor_facts Z hw one two
  have cc := prefix_chain Z it.1 it.2.1 hw wk gr kr kg density hd hv
  have proper := row_iteration_proper_l Z hw rule pr it γ D V hd hv
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have base := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain ⟨o, t, reg⟩ := preserve_two Z hw one two st.order proper cc gen base ez e chk full inj nat
  have ze := ZFC.models_zf_l ez
  have inc {x} (hx : M.mem x γ) : (later).CardinalLessOrEqual I (e x) (e γ) :=
    ZF.exists_inclusionInjection ze I (reg.1.1.transitive.memberSubset ((image_member_l e inj full).mpr hx))
  obtain_dep ⟨Q, py⟩ := ZF.exists_powerSet ze (e ω)
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection ze I (e γ)
  have wg := two.1.transitive κ kg ω wk
  have cap := prefix_bound_of_density Z hw rule pr it power ch inf density ez e chk (inc kg)
  exact ⟨o, t, reg, Q, py, (continuum_iff Z hw rule pr it gr wg hd hv gen ez e chk py
    ⟨reg.1, inc wg⟩ ⟨id, bij.1⟩).mpr cap⟩

namespace Miller

/-- Classical values under CH and the strict-prefix density estimate.
No preservation or final continuum assumption is required. -/
theorem omega_two_of_density {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (density : PrefixDensity pairs γ F K κ)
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
  obtain ⟨wk, kg, _, _, gr⟩ := successor_facts Z hw one two
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ :=
    dominating_lower Z hw it gr (two.1.transitive κ kg ω wk) hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨o, t, reg, Q, py, cap⟩ :=
    two_model Z hw one two power ch rule pr it density hd hv gen ez e chk full inj nat
  have dc := exact_dc ez nat py reg.1 (values _ reg) cap
  exact ⟨ez, e, chk, full, inj, nat, o, t, reg, dc.1, Q, py, dc.2⟩

end Miller

namespace Mathias

/-- Classical values under CH and the strict-prefix density estimate.
No preservation or final continuum assumption is required. -/
theorem omega_two_of_density {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (density : PrefixDensity pairs γ F K κ)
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
  obtain ⟨wk, kg, _, _, gr⟩ := successor_facts Z hw one two
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ :=
    exact_bds Z hw it gr (two.1.transitive κ kg ω wk) hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  obtain_dep ⟨o, t, reg, Q, py, cap⟩ :=
    two_model Z hw one two power ch rule pr it density hd hv gen ez e chk full inj nat
  obtain ⟨ub, dom, split⟩ := values _ reg
  have dc := exact_dc ez nat py reg.1 (fun μ X lt => dom.2.2 μ lt X) cap
  exact ⟨ez, e, chk, full, inj, nat, o, t, reg, ub, split, dom, Q, py, dc.2⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
