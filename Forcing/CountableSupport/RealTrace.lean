import YesMetaZFC.Model.Forcing.Iteration.Proper.Extension

/-! Positive membership witnesses for an internal real. Choice is made in
the generic extension. The resulting countable set of conditions need
not be old, which is why the proper covering theorem is needed later. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

/-- Select witnesses for a countable domain, retaining an internal set
of them. The relation need not be single-valued. -/
theorem small_witnesses {ω X Y H} (hw : M.IsOmega ω) (size : M.CardinalLessOrEqual pairs X ω)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Entry_d M x y H) :
    ∃ A, M.MemberSubset A Y ∧ M.CardinalLessOrEqual pairs A ω ∧
      ∀ x, M.mem x X → ∃ y, M.mem y A ∧ Entry_d M x y H := by
  obtain_dep ⟨f, hf, sel⟩ := ZFC.uniformize_l pairs Z (X := X) (Y := Y) (R := H) total
  obtain_dep ⟨A, range⟩ := ZF.exists_range_of_setFunction zf pairs hf.1 hf.2.1
  have onto : M.IsSetFunctionFromTo pairs f X A :=
    ⟨hf.1, hf.2.1, fun x hx => by
      obtain_dep ⟨y, _, xy⟩ := hf.2.2 x hx
      exact ⟨y, (range y).mpr ⟨x, xy⟩, xy⟩⟩
  refine ⟨A, ?_, ZF.ordinal_image_bound_l pairs zf (hw.isOrdinal (ZF.modelsKP zf))
    size onto ?_, ?_⟩
  · intro y hy
    obtain_dep ⟨x, xy⟩ := (range y).mp hy
    exact hf.output_mem_of_pairMember xy
  · intro y hy
    obtain_dep ⟨x, xy⟩ := (range y).mp hy
    exact ⟨x, hf.input_mem_of_pairMember xy, xy⟩
  · intro x hx
    obtain_dep ⟨y, hy, xy⟩ := onto.2.2 x hx
    exact ⟨y, hy, sel x y xy⟩

theorem countable_witnesses {ω X Y H} (hw : M.IsOmega ω) (sub : M.MemberSubset X ω)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Entry_d M x y H) :
    ∃ A, M.MemberSubset A Y ∧ M.CardinalLessOrEqual pairs A ω ∧
      ∀ x, M.mem x X → ∃ y, M.mem y A ∧ Entry_d M x y H :=
  small_witnesses Z hw (ZF.exists_inclusionInjection zf pairs sub) total

include Z in
/-- The ground relation of positive decisions on checked elements of W. -/
theorem decision_table (D V b t W : M.Domain) :
    ∃ H, ∀ i p, Entry_d M i p H ↔ M.mem i W ∧ M.mem p D ∧
      ∃ s, Check_d M b i s ∧ Mem_force_d M D V D p s t := by
  let ρ : Env M 4 := (((⟨fun _ => D, fun _ => D⟩ : Env M 1).push V).push b).push t
  let φ : BinarySchema 4 := { code := closedₛ .existsE (.conj
    (check_m (.bound 4) (.bound 2) .newest)
    (mem_force_m (.bound 6) (.bound 5) (.bound 6) (.bound 1) .newest (.bound 3))) }
  obtain_dep ⟨H, _, graph⟩ := name_rows_l M (ZF.modelsKP zf) (ZF.separates_l zf) φ ρ D W
  refine ⟨H, fun i p => (graph i p).trans ?_⟩
  simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    check_sat_l M zf.1, mem_force_sat_l M zf.1]
  rfl

variable {D V b : M.Domain} {U : M.Domain → Prop}
local_alias "extM" => extension_l M zf D V D U

/-- A subset of an old countable set uses only countably many positive witnesses.
The size bound is computed in the extension. -/
theorem subset_witnesses (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (base : M.mem b D) (ez : (extM).Models ZFC)
    (e : M.Domain → (extM).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) {ω} (hw : (extM).IsOmega (e ω))
    {W} (count : (extM).CardinalLessOrEqual
      (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) (e W) (e ω))
    {X : (extM).Domain} (sub : (extM).MemberSubset X (e W)) {t}
    (val : Qval_d M D V D U t X) :
    ∃ A, (extM).MemberSubset A (e D) ∧
      (extM).CardinalLessOrEqual
        (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) A (e ω) ∧
      ∀ y, y ∈ X → ∃ p s, e p ∈ A ∧ U p ∧ Qval_d M D V D U s y ∧
        (∃ i, M.mem i W ∧ Check_d M b i s) ∧ Mem_force_d M D V D p s t := by
  obtain_dep ⟨H, table⟩ := decision_table Z D V b t W
  obtain_dep ⟨γ, name⟩ := gname_exists_l zf base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf O gen name gv e checks
  have edge i p := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP zf)) ez.1 i p H
  have total : ∀ y, y ∈ X → ∃ q, q ∈ G ∧ Entry_d (extM) y q (e H) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (full W y).mp (sub y hy)
    obtain_dep ⟨s, hs, _, _⟩ := zf_check_l M zf base i
    obtain_dep ⟨p, hp, force⟩ := (qval_mem_forcing_l O zf gen (checks i s hs) val).mpr hy
    exact ⟨e p, (filter _).mpr ⟨p, hp, rfl⟩, (edge i p).mp
      ((table i p).mpr ⟨hi, (gen.proper p hp).1, s, hs, force⟩)⟩
  obtain_dep ⟨_, ix⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l ez)
    (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) sub
  obtain_dep ⟨_, iw⟩ := count
  obtain_dep ⟨A, inG, small, hits⟩ :=
    small_witnesses ez hw (ZF.exists_compositionInjection (ZFC.models_zf_l ez)
      (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) ix iw) (Y := G) (H := e H) total
  refine ⟨A, ?_, small, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := (filter y).mp (inG y hy)
    exact (full D _).mpr ⟨p, (gen.proper p hp).1, rfl⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := (full W y).mp (sub y hy)
    obtain_dep ⟨q, hq, hit⟩ := hits _ hy
    obtain ⟨p, hp, rfl⟩ := (filter q).mp (inG q hq)
    obtain_dep ⟨_, _, s, hs, force⟩ := (table i p).mp ((edge i p).mpr hit)
    exact ⟨p, s, hq, hp, checks i s hs, ⟨i, hi, hs⟩, force⟩

theorem real_witnesses (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (base : M.mem b D) (ez : (extM).Models ZFC)
    (e : M.Domain → (extM).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (inj : Function.Injective e) {ω} (hw : (extM).IsOmega (e ω))
    {X : (extM).Domain} (sub : (extM).MemberSubset X (e ω)) {t}
    (val : Qval_d M D V D U t X) :
    ∃ A, (extM).MemberSubset A (e D) ∧
      (extM).CardinalLessOrEqual
        (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) A (e ω) ∧
      ∀ y, y ∈ X → ∃ p s, e p ∈ A ∧ U p ∧ Qval_d M D V D U s y ∧
        (∃ i, M.mem i ω ∧ Check_d M b i s) ∧ Mem_force_d M D V D p s t :=
  subset_witnesses Z O gen base ez e checks full inj hw (W := ω)
    (ZF.exists_inclusionInjection (ZFC.models_zf_l ez)
      (kpair_interpretation_l (extM) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))) (fun _ h => h)) sub val

end InfinitaryCombinatorics.CountableSupport
