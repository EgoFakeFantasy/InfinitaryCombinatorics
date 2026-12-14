import UnboundedLimit

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω X b α β B R D V δ F K : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- A CH bound inside a quotient gives all five minima with witnesses
calculated there, including diagonalization against its own countable families. -/
theorem values_of_ch {κ P} (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (cap : M.CardinalLessOrEqual pairs P κ) :
    LeastSize pairs κ (UnboundedFamily pairs ω) ∧
    LeastSize pairs κ (SplittingFamily M ω) ∧
    LeastSize pairs κ (ReapingFamily M ω) ∧
    LeastSize pairs κ (DominatingFamily pairs ω) ∧ M.IsCardinalOf pairs κ P := by
  obtain_dep ⟨A, mem, split, reap⟩ := full_families Z hw power
  have sub : M.MemberSubset A P := fun X hx => (power X).mpr ((mem X).mp hx).1
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g, hg⟩ := cap
  obtain ⟨ub, sp, rp⟩ := small_bsr Z hw one ⟨g, hg⟩ split
    (ZF.exists_compositionInjection zf pairs hi hg) reap
  refine ⟨ub, sp, rp, exact_dc Z hw power (one.isCardinal zf pairs) ?_ ⟨g, hg⟩⟩
  intro μ X lt size dom
  obtain_dep ⟨h, hh, bound⟩ := countable_bounds Z hw one μ X lt size dom.1
  obtain_dep ⟨f, hf, le⟩ := dom.2 h hh
  exact Strict_d.not_ge Z hw (dom.1 f hf) hh (bound f hf) le

namespace Miller

/-- Every strict prefix, even at countable cofinality, satisfies CH and
the five displayed equalities. The power set here belongs to this prefix. -/
theorem prefix_values {κ γ P} {ρ : Env M 0} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (lt : M.mem β γ) (hd : Entry_d M β D F) (hv : Entry_d M β V K)
    (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (later).IsOmega (e ω) ∧ (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧
        LeastSize (pairing ez) (e κ) (UnboundedFamily (pairing ez) (e ω)) ∧
        LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) ∧
        LeastSize (pairing ez) (e κ) (ReapingFamily (later) (e ω)) ∧
        LeastSize (pairing ez) (e κ) (DominatingFamily (pairing ez) (e ω)) ∧
        (later).IsCardinalOf (pairing ez) (e κ) Q := by
  have st := it.1.stages β D V hd hv
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  have proper := row_iteration_proper_l Z hw rule pr it β D V hd hv
  obtain_dep ⟨E, _, size, dense⟩ :=
    prefix_density Z hw one two power ch presentation.projections realSized sepFactor it β D V lt hd hv
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have base := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l st.order zf gen base
  have ez := preserves_zfc_l st.order Z gen
  have ze := ZFC.models_zf_l ez
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l st.order zf gen) hw (fun C => KP.difference_exists_d (ZF.modelsKP ze) C (e ω))
  have first := proper_omega_one_l st.order Z gen hw proper base e inj full chk one
  obtain_dep ⟨Q, py⟩ := ZF.exists_powerSet ze (e ω)
  have cap := proper_continuum Z hw power ch (successor_facts Z hw one two).2.2.1
    size dense st.order proper gen base ez e chk full inj nat py
  exact ⟨ez, e, chk, nat, first, Q, py, values_of_ch ez nat first py cap⟩

/-- For the last row, persistence of the same family at the indicated
countable-cofinality cuts suffices. This test concerns original witnesses. -/
theorem unbounded_omega_iff {ρ : Env M 0} {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf β) (large : M.mem ω cf)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ f, M.mem f X → M.IsSetFunctionFromTo pairs f ω ω) :
    UnboundedAt Z ω X b D V U ↔
      ∀ α a B R, M.mem α β → M.IsOrdinalAddition pairs a α ω → M.mem a β →
        Entry_d M a B F → Entry_d M a R K →
        UnboundedAt Z ω X b B R (fun p => M.mem p B ∧ U p) := by
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  constructor
  · intro final α a B R _ _ ha hb hr
    exact unbounded_prefix Z it.1 lim.1 hd hv gen ha hb hr final
  intro tests
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  apply (unbounded_limit Z hw rule pr it hc large hd hv gen family).mpr
  intro α ha
  obtain_dep ⟨a, add, _, le, lt, _⟩ := ZF.oa_omega_bound_l zf pairs hw lim hc large ha
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd lt
  exact ⟨a, B, R, lt, (lim.1.mem lt).transitive.memberSubset le, hb, hr,
    tests α a B R ha add lt hb hr⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
