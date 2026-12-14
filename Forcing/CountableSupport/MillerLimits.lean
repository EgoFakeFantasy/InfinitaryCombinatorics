import SplitLimit
import LongIterations
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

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

/-- Cofinal tests at α + ω, with ordinal addition in the ground model.
No well-foundedness of the external iteration order is needed. -/
def OmegaTests (ω S R b γ F K : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∀ α β B T, M.mem α γ → M.IsOrdinalAddition pairs β α ω → M.mem β γ →
    Entry_d M β B F → Entry_d M β T K →
    PreservedAt Z ω S R b B T (fun p => M.mem p B ∧ U p)

theorem omega_tests_iff {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ground : Survive M ω S R) :
    PreservedAt Z ω S R b D V U ↔ OmegaTests Z ω S R b γ F K U := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  constructor
  · intro final α β B T _ _ hb hB hT
    exact preserved_prefix Z it.1 lim.1 hd hv gen hb hB hT final
  intro tests
  apply (survival_limit Z it.1 lim.1 hd hv gen
    (read_reals Z hw rule pr it hc large hd hv gen) ground).mpr
  intro α ha
  obtain_dep ⟨β, add, _, ab, hb, _⟩ := ZF.oa_omega_bound_l zf pairs hw lim hc large ha
  obtain_dep ⟨B, T, hB, hT⟩ := prefix_rows Z it.1 hd hb
  exact ⟨β, B, T, hb, (lim.1.mem hb).transitive.memberSubset ab, hB, hT,
    tests α β B T ha add hb hB hT⟩

include Z in
/-- The canonical pair consists of the power set and its subfamily of
infinite subsets. No CH or well-ordering of the reals is used here. -/
theorem full_families {P} (hw : M.IsOmega ω) (power : M.IsPowerSetOf P ω) :
    ∃ A, (∀ X, M.mem X A ↔ InfiniteReal_d M ω X) ∧ Survive M ω P A := by
  let η := (Definable.nilEnv ω).push ω
  let φ : UnarySchema 1 := { code := closedₛ infiniteReal_m (.bound 1) .newest }
  have read X : φ.denote η X ↔ InfiniteReal_d M ω X :=
    readₛ infiniteReal_sat_l M (η.push X) (.bound 1) .newest
  obtain_dep ⟨A, sep⟩ := ZF.separation_exists_d zf φ η P
  have mem X : M.mem X A ↔ InfiniteReal_d M ω X :=
    ⟨fun h => (read X).mp ((sep X).mp h).2,
      fun h => (sep X).mpr ⟨(power X).mpr h.1, (read X).mpr h⟩⟩
  have big : InfiniteReal_d M ω ω := by
    refine ⟨fun _ h => h, fun n hn => ?_⟩
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    exact ⟨m, hm, succ.predecessor_mem⟩
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  refine ⟨A, mem, ⟨fun X => (power X).mp, ?_⟩, fun X => (mem X).mp, ?_⟩
  · intro Y sub unbounded
    obtain_dep ⟨f, hf, pick⟩ := later_point Z (Y := Y) (w := ω) ⟨sub, unbounded⟩
    obtain_dep ⟨u, fu, up⟩ := later_point Z big
    obtain_dep ⟨g, hg, comp⟩ := ZF.exists_compositionFunction zf pairs hf fu
    obtain_dep ⟨X, xw, cut⟩ := cutter Z hw hg
    refine ⟨X, (power X).mpr xw, cut f Y hf ⟨o, ho, ?_⟩ pick⟩
    intro i _ _ x y ix iy
    obtain_dep ⟨_, a, ia, ay⟩ := (comp i y).mp iy
    exact (hf.1.2 i a x ia ix) ▸ (up a y ay).1
  · intro X sub
    by_cases hx : InfiniteReal_d M ω X
    · refine ⟨X, (mem X).mpr hx, fun split => ?_⟩
      obtain_dep ⟨m, hm, _, no⟩ := (split o ho).2
      exact no hm
    refine ⟨ω, (mem ω).mpr big, fun split => hx ⟨sub, ?_⟩⟩
    intro i hi
    obtain_dep ⟨m, _, im, mx⟩ := (split i hi).1
    exact ⟨m, mx, im⟩

namespace Miller

/-- Conditional on preservation along the α + ω cuts. The density,
chain condition and final cardinal arithmetic come from `omega_two`.
Preservation at these cuts is still required. -/
theorem values_of_omega_tests {κ P} {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (tests : ∀ A, (∀ X, M.mem X A ↔ InfiniteReal_d M ω X) →
      OmegaTests Z ω P A b γ F K U) :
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
  obtain_dep ⟨A, mem, ground⟩ := full_families Z hw power
  obtain ⟨wk, kg, _, _, gr⟩ := successor_facts Z hw one two
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  have kept := (omega_tests_iff Z hw rule pr it gr (two.1.transitive κ kg ω wk)
    hd hv gen ground).mpr (tests A mem)
  obtain ⟨split, reap⟩ := (preserved_iff Z (it.1.stages γ D V hd hv).base e chk).mp kept
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  have cap : (later).CardinalLessOrEqual (pairing ez) (e P) (e κ) :=
    ⟨e g, image_injection_l e inj full hg.1⟩
  have sub : (later).MemberSubset (e A) (e P) := (subset_iff e inj full).mpr
    (fun X hx => (power X).mpr ((mem X).mp hx).1)
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ez) (pairing ez) sub
  obtain ⟨ub, sp, rp⟩ := small_bsr ez nat first cap split
    (ZF.exists_compositionInjection (ZFC.models_zf_l ez) (pairing ez) hi (image_injection_l e inj full hg.1)) reap
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, sp, dom, rp, cont⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
