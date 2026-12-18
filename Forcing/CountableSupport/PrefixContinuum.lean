import MathiasExact
import MillerLower
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.CountableUnion

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate Layer_d / layer_m (P w F C G a Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ P ∧ atStage_sat_l(w, F, C, G, x, a)⟫

/-- Count the union inside the final model. The sequence of layers is
an internal set, even though the prefix embeddings are external maps. -/
theorem count_layers {w F C G γ P κ} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w κ)
    (len : M.CardinalLessOrEqual pairs γ κ)
    (cover : ∀ x, M.mem x P → ∃ a, M.mem a γ ∧ AtStage_d M w F C G x a)
    (bound : ∀ a, M.mem a γ → ∃ Y, Layer_d M P w F C G a Y ∧ M.CardinalLessOrEqual pairs Y κ) :
    M.CardinalLessOrEqual pairs P κ := by
  obtain_dep ⟨Q, power⟩ := ZF.exists_powerSet zf P
  let ρ := (((((Definable.nilEnv P).push P).push w).push F).push C).push G
  let φ : BinarySchema 5 := {
    code := closedₛ layer_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a Y : φ.denote ρ a Y ↔ Layer_d M P w F C G a Y :=
    readₛ layer_sat_l M Z.1 ((ρ.push a).push Y) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := Q) (by
    intro a ha
    obtain_dep ⟨Y, hy, _⟩ := bound a ha
    exact ⟨Y, (power Y).mpr (fun x hx => ((hy x).mp hx).1), (rel a Y).mpr hy⟩)
  obtain_dep ⟨D, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 len fn.1 fn.2.1 range)
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨a, ha, h⟩ := cover x hx
      obtain_dep ⟨Y, _, ay⟩ := fn.2.2 a ha
      exact ⟨Y, (range Y).mpr ⟨a, ay⟩, (((rel a Y).mp (law a Y ay)) x).mpr ⟨hx, h⟩⟩
    · rintro ⟨Y, hy, hx⟩
      obtain_dep ⟨a, ay⟩ := (range Y).mp hy
      exact (power Y).mp (fn.output_mem_of_pairMember ay) x hx
  · intro Y hy
    obtain_dep ⟨a, ay⟩ := (range Y).mp hy
    obtain_dep ⟨X, h, small⟩ := bound a (fn.input_mem_of_pairMember ay)
    have eq := Z.1.eq_of_same_members Y X
      (fun x => (((rel a Y).mp (law a Y ay)) x).trans (h x).symm)
    exact eq.symm ▸ small

noncomputable abbrev pairing {N : Structure.{u}} (h : N.Models ZFC) :=
  kpair_interpretation_l N h.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l h)))

variable {ω δ F K γ D V b : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Size of the image of each prefix's own power set. Measured in the
final extension, so no preservation of a prefix cardinal is implicit. -/
def PrefixBound (ez : (later).Models ZFC) (γ F K : M.Domain) (κ : (later).Domain) : Prop :=
  ∀ α B R, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
    ∀ j, PrefixMap Z B R D V U j →
      let E := extension_l M zf B R B (fun p => M.mem p B ∧ U p)
      ∀ w P, E.IsOmega w → E.IsPowerSetOf P w → (later).CardinalLessOrEqual (pairing ez) (j P) κ

/-- Which reals in the final extension have names over a given row. -/
def StageCodes (γ F K ω : M.Domain) (e : M.Domain → (later).Domain)
    (C G : (later).Domain) : Prop :=
  ∀ α B R, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
    ∀ X, (later).MemberSubset X (e ω) →
      (AtStage_d (later) (e ω) (e F) C G X (e α) ↔
        ∃ r, Name_d M B r ∧ Qval_d M D V D U r X)

/-- Each layer is the full image of one prefix power set. Its size
bound is available for counting and for reflection in the final model. -/
theorem small_layers (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (nat : (later).IsOmega (e ω)) {κ P C G} (power : (later).IsPowerSetOf P (e ω))
    (table : StageCodes Z γ F K ω e C G) (bound : PrefixBound Z ez γ F K κ) :
    ∀ a, a ∈ e γ → ∃ Y, Layer_d (later) P (e ω) (e F) C G a Y ∧
      (later).CardinalLessOrEqual (pairing ez) Y κ := by
  have L := (sys.stages γ D V hd hv).order
  intro a ha
  obtain ⟨α, hα, rfl⟩ := (full γ a).mp ha
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hα
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset hα)
  obtain_dep ⟨j, h⟩ := prefix_model Z (sys.stages α B R hb hr).order L link gen
  obtain_dep ⟨w, wn⟩ := ZF.exists_omega (ZFC.models_zf_l h.zfc)
  obtain_dep ⟨Y, py⟩ := ZF.exists_powerSet (ZFC.models_zf_l h.zfc) w
  refine ⟨j Y, ?_, bound α B R hα hb hr j h w Y wn py⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (h.full Y x).mp hx
    have sub := (PrefixMap.real_iff Z h L gen wn nat y).mpr ((py y).mp hy)
    obtain_dep ⟨r, nr, val⟩ := value_name_l (M := M) (B := B) (R := R) (z := B)
      (U := fun p => M.mem p B ∧ U p) y
    exact ⟨(power _).mpr sub, (table α B R hα hb hr _ sub).mpr ⟨r, nr, h.names y r val⟩⟩
  · rintro ⟨hx, code⟩
    have sub := (power x).mp hx
    obtain_dep ⟨r, nr, val⟩ := (table α B R hα hb hr x sub).mp code
    obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
    have same := qval_unique_l (h.names y r vy) val
    subst x
    exact (h.full Y _).mpr ⟨y, (py y).mpr ((PrefixMap.real_iff Z h L gen wn nat y).mp sub), rfl⟩

/-- The continuum is bounded by κ precisely when the earlier continua
are bounded by κ, provided the index set also has size at most κ. -/
theorem continuum_iff_of_cover {cf} (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (proper : Proper_d pairs ω D V D)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {κ P} (power : (later).IsPowerSetOf P (e ω))
    (inf : (later).IsInfiniteCardinal (pairing ez) (e ω) κ)
    (len : (later).CardinalLessOrEqual (pairing ez) (e γ) κ) :
    (later).CardinalLessOrEqual (pairing ez) P κ ↔ PrefixBound Z ez γ F K κ := by
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have small : M.CardinalLessOrEqual pairs ω ω := ⟨id, bij.1⟩
  obtain_dep ⟨_, j, check, full, inj, nat, read⟩ :=
    read_with_cover Z hw small sys supp proper (bounded_limit_of_large Z hc large) hd hv gen
  have eq : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base a
    exact qval_unique_l (check a s cs) (chk a s cs)
  subst j
  have L := (sys.stages γ D V hd hv).order
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  have ord := seq.isLimitOrdinal.1
  constructor
  · rintro ⟨f, hf⟩ α B R ha hb hr j h
    intro E w Y wn py
    have sub : (later).MemberSubset (j Y) P := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (h.full Y x).mp hx
      exact (power _).mpr ((PrefixMap.real_iff Z h L gen wn nat y).mpr ((py y).mp hy))
    obtain_dep ⟨k, hk⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ez) (pairing ez) sub
    exact ZF.exists_compositionInjection (ZFC.models_zf_l ez) (pairing ez) hk hf
  intro bound
  obtain_dep ⟨C, G, table⟩ := stage_formula Z sys ord hd hv gen e chk full inj ω
  apply count_layers ez (F := e F) (C := C) (G := G) nat inf len
  · intro x hx
    have sub := (power x).mp hx
    obtain_dep ⟨α, B, R, r, ha, hb, hr, _, nr, val⟩ := read x sub
    exact ⟨e α, (full γ _).mpr ⟨α, ha, rfl⟩, (table α B R ha hb hr x sub).mpr ⟨r, nr, val⟩⟩
  exact small_layers Z sys ord hd hv gen ez e full nat power table bound

theorem continuum_iff {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {κ P} (power : (later).IsPowerSetOf P (e ω))
    (inf : (later).IsInfiniteCardinal (pairing ez) (e ω) κ)
    (len : (later).CardinalLessOrEqual (pairing ez) (e γ) κ) :
    (later).CardinalLessOrEqual (pairing ez) P κ ↔ PrefixBound Z ez γ F K κ :=
  continuum_iff_of_cover Z hw it.1 it.2.1 (row_iteration_proper_l Z hw rule pr it γ D V hd hv)
    hc large hd hv gen ez e chk power inf len

theorem function_space_bound {w P X} (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs X w w) : M.CardinalLessOrEqual pairs X P := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtain_dep ⟨Q, pq⟩ := ZF.exists_powerSet zf W
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs w
  have refl : M.CardinalLessOrEqual pairs w w := ⟨id, bij.1⟩
  obtain_dep ⟨f, hf⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨g, hg⟩ := ZF.power_injection_l pairs zf pq power hf
  have sub : M.MemberSubset X Q := fun x hx => (pq x).mpr (graph_sub Z prod ((space x).mp hx))
  obtain_dep ⟨h, hh⟩ := ZF.exists_inclusionInjection zf pairs sub
  exact ZF.exists_compositionInjection zf pairs hh hg

/-- All functions form a dominating family of size at most continuum,
by injecting their graphs into the power set of omega. -/
theorem all_functions {w P} (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ X, M.CardinalLessOrEqual pairs X P ∧ DominatingFamily pairs w X := by
  obtain_dep ⟨X, space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  exact ⟨X, function_space_bound Z hw power space, fun x => (space x).mp,
    fun x hx => ⟨x, (space x).mpr hx, o, ho, fun i _ _ a c ia ic => Or.inl (hx.1.2 i a c ia ic)⟩⟩

theorem exact_dc {w P ν} (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (card : M.IsCardinal pairs ν)
    (lower : ∀ μ X, M.mem μ ν → M.CardinalLessOrEqual pairs X μ → ¬ DominatingFamily pairs w X)
    (upper : M.CardinalLessOrEqual pairs P ν) :
    LeastSize pairs ν (DominatingFamily pairs w) ∧ M.IsCardinalOf pairs ν P := by
  obtain_dep ⟨X, ⟨f, hf⟩, dom⟩ := all_functions Z hw power
  obtain_dep ⟨g, hg⟩ := upper
  refine ⟨⟨card, ⟨X, ZF.exists_compositionInjection zf pairs hf hg, dom⟩,
    fun μ lt Y => lower μ Y lt⟩, card, ?_⟩
  apply Structure.Equinumerous.symm zf pairs
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨μ, lt, h, hh⟩ := ZF.ordinal_small_bound_l pairs zf card.1
    (show M.CardinalLess pairs P ν from ⟨⟨g, hg⟩, no⟩)
  exact lower μ X lt (ZF.exists_compositionInjection zf pairs hf hh) dom

/-- This criterion isolates the remaining cardinal arithmetic. Its
forward direction is the estimate on each embedded prefix power set.
Its reverse direction counts the union via the internal layer formula. -/
theorem exact_iff {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (nat : (later).IsOmega (e ω))
    {ν P} (power : (later).IsPowerSetOf P (e ω))
    (inf : (later).IsInfiniteCardinal (pairing ez) (e ω) ν)
    (len : (later).CardinalLessOrEqual (pairing ez) (e γ) ν)
    (lower : ∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual (pairing ez) X μ →
      ¬ DominatingFamily (pairing ez) (e ω) X) :
    (LeastSize (pairing ez) ν (DominatingFamily (pairing ez) (e ω)) ∧
      (later).IsCardinalOf (pairing ez) ν P) ↔ PrefixBound Z ez γ F K ν := by
  have eq := continuum_iff Z hw rule pr it hc large hd hv gen ez e chk power inf len
  constructor
  · intro h
    obtain_dep ⟨f, hf⟩ := h.2.2.symm (ZFC.models_zf_l ez) (pairing ez)
    exact eq.mp ⟨f, hf.1⟩
  · intro cap
    exact exact_dc ez nat power inf.1 lower (eq.mpr cap)

namespace Miller

theorem continuum_criterion {cf} {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      ∀ ν P, (later).IsCofinality I ν (e γ) → (later).IsPowerSetOf P (e ω) →
        (later).CardinalLessOrEqual I (e ω) ν → (later).CardinalLessOrEqual I (e γ) ν →
        ((LeastSize I ν (DominatingFamily I (e ω)) ∧ (later).IsCardinalOf I ν P) ↔
        PrefixBound Z ez γ F K ν) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ := dominating_lower Z hw it hc large hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν P cof power inf len
  exact exact_iff Z hw rule pr it hc large hd hv gen ez e chk nat power ⟨cof.1, inf⟩ len (values ν cof)

end Miller

namespace Mathias

theorem continuum_criterion {cf} {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      ∀ ν P, (later).IsCofinality I ν (e γ) → (later).IsPowerSetOf P (e ω) →
        (later).CardinalLessOrEqual I (e ω) ν → (later).CardinalLessOrEqual I (e γ) ν →
        ((LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (SplittingFamily (later) (e ω)) ∧
          LeastSize I ν (DominatingFamily I (e ω)) ∧ (later).IsCardinalOf I ν P) ↔
        PrefixBound Z ez γ F K ν) := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, values⟩ := exact_bds Z hw it hc large hd hv gen
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  refine ⟨ez, e, chk, full, inj, nat, ?_⟩
  intro I ν P cof power inf len
  obtain ⟨ub, dom, split⟩ := values ν cof
  have eq := exact_iff Z hw rule pr it hc large hd hv gen ez e chk nat power ⟨cof.1, inf⟩ len
    (fun μ X lt => dom.2.2 μ lt X)
  exact ⟨fun h => eq.mp h.2.2, fun cap => ⟨ub, split, eq.mpr cap⟩⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
