import RealTables

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/-- Internal choice of stages followed by an internal cofinality bound.
In particular, X need not be a ground-model family. -/
theorem stage_bound {γ ν μ W C G F X}
    (cf : M.IsCofinality pairs ν γ) (lt : M.mem μ ν) (small : M.CardinalLessOrEqual pairs X μ)
    (read : ∀ x, M.mem x X → ∃ i, M.mem i γ ∧ AtStage_d M W F C G x i) :
    ∃ a, M.mem a γ ∧ ∀ x, M.mem x X →
      ∃ i, M.mem i γ ∧ (i = a ∨ M.mem i a) ∧ AtStage_d M W F C G x i := by
  let ρ := ((((Definable.nilEnv W).push W).push F).push C).push G
  let φ : BinarySchema 4 := {
    code := closedₛ atStage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x i : φ.denote ρ x i ↔ AtStage_d M W F C G x i :=
    readₛ atStage_sat_l M Z.1 ((ρ.push x).push i) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H, fn, choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := γ) (by
    intro x hx
    obtain_dep ⟨i, hi, h⟩ := read x hx
    exact ⟨i, hi, (rel x i).mpr h⟩)
  obtain_dep ⟨Y, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset Y γ := fun i hi =>
    ((range i).mp hi).elim fun _ h => fn.output_mem_of_pairMember h
  have onto : M.IsSetFunctionFromTo pairs H X Y :=
    ⟨fn.1, fn.2.1, fun x hx => (fn.2.2 x hx).imp (fun i h => ⟨(range i).mpr ⟨x, h.2⟩, h.2⟩)⟩
  have size := ZF.ordinal_image_bound_l pairs zf (cf.1.1.mem lt) small onto
    (fun i hi => ((range i).mp hi).imp (fun x h => ⟨fn.input_mem_of_pairMember h, h⟩))
  obtain_dep ⟨a, ha, bound⟩ := (ZF.small_subset_bounded_l pairs zf cf sub lt size).exists_bound
  refine ⟨a, ha, fun x hx => ?_⟩
  obtain_dep ⟨i, hi, xi⟩ := fn.2.2 x hx
  exact ⟨i, hi, bound i ((range i).mpr ⟨x, xi⟩), (rel x i).mp (choice x i xi)⟩

variable {D V b δ F K γ ω : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

theorem prefix_rows (sys : Row_system_d pairs δ F K b) (hd : Entry_d M γ D F)
    {α} (ha : M.mem α γ) : ∃ B R, Entry_d M α B F ∧ Entry_d M α R K := by
  have a := sys.conditions.1.transitive γ ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩) α ha
  obtain_dep ⟨B, hb⟩ := (sys.conditions.2.2 α).mp a
  obtain_dep ⟨R, hr⟩ := (sys.relations.2.2 α).mp a
  exact ⟨B, R, hb, hr⟩

/-- A common strict prefix for all members of a family smaller than the
cofinality of the length *as computed in the final extension*. Individual
names come from that prefix. The family itself may be new. -/
theorem common_prefix (sys : Row_system_d pairs δ F K b)
    (ord : M.IsOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (gen : Generic_d M D V D U) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) {W : M.Domain}
    (read : ∀ x, (later).MemberSubset x (e W) → ∃ α B R r,
      M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
      Name_d M B r ∧ Qval_d M D V D U r x)
    {ν μ X : (later).Domain}
    (cf : (later).IsCofinality (kpair_interpretation_l (later) ez.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) ν (e γ))
    (lt : μ ∈ ν) (size : (later).CardinalLessOrEqual (kpair_interpretation_l (later) ez.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) X μ)
    (reals : ∀ x, x ∈ X → (later).MemberSubset x (e W)) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
      ∃ j, PrefixMap Z B R D V U j ∧ ∀ x, x ∈ X → ∃ y, j y = x := by
  obtain_dep ⟨C, G, formula⟩ := stage_formula Z sys ord hd hv gen e checks full inj W
  obtain_dep ⟨a, ha, bound⟩ := stage_bound ez cf lt size (W := e W) (C := C) (G := G) (F := e F) (by
    intro x hx
    obtain_dep ⟨α, B, R, r, ha, hb, hr, nr, val⟩ := read x (reals x hx)
    exact ⟨e α, (full γ _).mpr ⟨α, ha, rfl⟩,
      (formula α B R ha hb hr x (reals x hx)).mpr ⟨r, nr, val⟩⟩)
  obtain ⟨α, hα, rfl⟩ := (full γ a).mp ha
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hα
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset hα)
  obtain_dep ⟨j, map⟩ := prefix_model Z (sys.stages α B R hb hr).order (sys.stages γ D V hd hv).order link gen
  refine ⟨α, B, R, hα, hb, hr, j, map, ?_⟩
  intro x hx
  obtain_dep ⟨i, hi, le, code⟩ := bound x hx
  obtain ⟨β, hβ, rfl⟩ := (full γ i).mp hi
  have inc : M.MemberSubset β α := le.elim (fun eq => by
    have same := inj eq
    subst β
    exact fun _ h => h) (fun h => (ord.mem hα).transitive.memberSubset ((image_member_l e inj full).mp h))
  obtain_dep ⟨P, T, hp, ht⟩ := prefix_rows Z sys hd hβ
  obtain_dep ⟨r, nr, val⟩ := (formula β P T hβ hp ht x (reals x hx)).mp code
  have nb := row_name_l (sys.links β α P T B R hp ht hb hr inc) nr
  obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nb
  exact ⟨y, qval_unique_l (map.names y r vy) val⟩

/-- All countable ground domains are allowed, including ω × ω for
function graphs. Ground cofinality is used for reading one object.
Final cofinality controls how many objects can be read together. -/
theorem read_families {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf W}
    (hw : M.IsOmega ω) (smallW : M.CardinalLessOrEqual pairs W ω)
    (rule : Row_rule_d pairs true ω φ ρ) (proper : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν μ X, (later).IsCofinality I ν (e γ) → μ ∈ ν →
        (later).CardinalLessOrEqual I X μ → (∀ x, x ∈ X → (later).MemberSubset x (e W)) →
        ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
          ∃ j, PrefixMap Z B R D V U j ∧ ∀ x, x ∈ X → ∃ y, j y = x := by
  obtain_dep ⟨ez, e, checks, full, inj, omega, read⟩ :=
    read_subsets Z hw smallW rule proper it hc large hd hv gen
  obtain_dep ⟨_, seq⟩ := hc.hasCofinalSequence
  refine ⟨ez, e, checks, full, inj, omega, ?_⟩
  intro I ν μ X cof lt size sub
  refine common_prefix Z it.1 seq.isLimitOrdinal.1 hd hv gen ez e checks full inj
    (W := W) ?_ cof lt size sub
  intro x hx
  obtain_dep ⟨α, B, R, r, ha, hb, hr, _, nr, val⟩ := read x hx
  exact ⟨α, B, R, r, ha, hb, hr, nr, val⟩

end InfinitaryCombinatorics.CountableSupport
