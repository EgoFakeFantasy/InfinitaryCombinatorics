import CHTower
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

variable (M : Structure.{u}) in
set_predicate Witness_d / witness_m (ω F X i) in M :=
  ⟪∃ Y, entry_sat_l(i, Y, F) ∧ tailSub_sat_l(ω, Y, X)⟫

variable (M : Structure.{u}) in
set_predicate Generated_d / generated_m (ω F X) in M :=
  ⟪∃ i, witness_sat_l(ω, F, X, i)⟫

variable {ω κ P D : M.Domain}

/-- A countable list of members is refined by a single level of the
tower. Regularity bounds the chosen indices strictly below ω₁. -/
theorem common_level {E F L} (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (seq : M.IsSetFunctionFromTo pairs F κ P)
    (levels : ∀ i, M.mem i κ → TowerAt_d M ω E F i)
    (size : M.CardinalLessOrEqual pairs L ω)
    (gen : ∀ X, M.mem X L → Generated_d M ω F X) :
    ∃ i, M.mem i κ ∧ ∃ B, Entry_d M i B F ∧ ∀ X, M.mem X L → TailSub_d M ω B X := by
  let η := ((Definable.nilEnv F).push ω).push F
  let φ : BinarySchema 2 := {
    code := closedₛ witness_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law X i : φ.denote η X i ↔ Witness_d M ω F X i :=
    readₛ witness_sat_l M Z.1 ((η.push X).push i) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := L) (Y := κ) (by
    intro X hx
    obtain_dep ⟨i, Y, iy, tail⟩ := gen X hx
    exact ⟨i, seq.input_mem_of_pairMember iy, (law X i).mpr ⟨Y, iy, tail⟩⟩)
  obtain_dep ⟨γ, two⟩ := ZF.exists_hartogsNumber zf pairs κ
  obtain ⟨wk, _, _, reg, _⟩ := successor_facts Z hw one two
  obtain_dep ⟨i, hi, bound⟩ := ZF.ord_range_bound_l pairs zf reg wk size fn
  obtain_dep ⟨B, _, ib⟩ := seq.2.2 i hi
  have good := levels i hi B ib
  refine ⟨i, hi, B, ib, fun X hx => ?_⟩
  obtain_dep ⟨j, ji, xj⟩ := bound.2.2 X hx
  obtain_dep ⟨Y, jy, tail⟩ := (law X j).mp (pick X j xj)
  exact tail_trans Z hw good.1.1 (good.2.2 j ji Y jy) tail

/-- Convert lower bounds modulo finite to simultaneous actual refinements
past a prescribed cutoff, using closure under finite deletions. -/
theorem refine_pair (hw : M.IsOmega ω) (sub : ∀ B, M.mem B D → M.MemberSubset B ω)
    (up : ∀ B, M.mem B D → ∀ V, M.MemberSubset V ω → TailSub_d M ω B V → M.mem V D)
    (lb : ∀ L, M.MemberSubset L D → M.CardinalLessOrEqual pairs L ω →
      ∃ B, M.mem B D ∧ ∀ X, M.mem X L → TailSub_d M ω B X)
    {X Y k} (hx : M.mem X D) (hy : M.mem Y D) (hk : M.mem k ω) :
    ∃ V, M.mem V D ∧ M.MemberSubset V X ∧ M.MemberSubset V Y ∧ ∀ x, M.mem x V → M.mem k x := by
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  obtain_dep ⟨U, unit⟩ := KP.exists_insert kp o X
  obtain_dep ⟨L, pair⟩ := KP.exists_insert kp U Y
  have small := ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw
    (ZF.exists_inclusionInjection zf pairs (fun x h => (empty x h).elim)) unit) pair
  obtain_dep ⟨B, bd, below⟩ := lb L (by
    intro x h
    rcases (pair x).mp h with hu | rfl
    · exact ((unit x).mp hu).elim (fun e => (empty x e).elim) (fun eq => eq.symm ▸ hx)
    exact hy) small
  obtain_dep ⟨a, ha, tx⟩ := below X ((pair X).mpr (.inl ((unit X).mpr (.inr rfl))))
  obtain_dep ⟨b, hb, ty⟩ := below Y ((pair Y).mpr (.inr rfl))
  obtain_dep ⟨n, hn, an, bn⟩ := above_two Z hw ha hb
  obtain_dep ⟨t, ht, nt, kt⟩ := above_two Z hw hn hk
  let ψ : UnarySchema 1 := { code := closedₛ .mem (.bound 1) .newest }
  obtain_dep ⟨V, spec⟩ := ZF.separation_exists_d zf ψ ((Definable.nilEnv t).push t) B
  have cut x : M.mem x V ↔ M.mem x B ∧ M.mem t x := spec x
  have vb : M.MemberSubset V B := fun x h => ((cut x).mp h).1
  have vw : M.MemberSubset V ω := fun x h => sub B bd x (vb x h)
  have tr x h := ((hw.isOrdinal kp).mem (vw x h)).transitive t ((cut x).mp h).2
  have mid := ((hw.isOrdinal kp).mem ht).transitive n nt
  exact ⟨V, up B bd V vw ⟨t, ht, fun x h g => (cut x).mpr ⟨h, g⟩⟩,
    fun x h => tx x (vb x h) (tr x h a (mid a an)),
    fun x h => ty x (vb x h) (tr x h b (mid b bn)), fun x h => tr x h k kt⟩

theorem of_ch (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P) :
    ∃ D, M.MemberSubset D P ∧ PBase_d pairs ω D := by
  obtain_dep ⟨E, bij⟩ := ch.2
  obtain_dep ⟨F, seq, levels⟩ := tower Z hw one power bij.1.1
  let η := ((Definable.nilEnv F).push ω).push F
  let φ : UnarySchema 2 := { code := closedₛ generated_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, spec⟩ := ZF.separation_exists_d zf φ η P
  have law X : M.mem X D ↔ M.MemberSubset X ω ∧ Generated_d M ω F X :=
    (spec X).trans (and_congr (power X) (readₛ generated_sat_l M Z.1 (η.push X)
      (.bound 2) (.bound 1) .newest))
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  have inc i X (ix : Entry_d M i X F) : M.mem X D :=
    (law X).mpr ⟨(power X).mp (seq.output_mem_of_pairMember ix), i, X, ix,
      o, ho, fun _ h _ => h⟩
  have lb L (sub : M.MemberSubset L D) (size : M.CardinalLessOrEqual pairs L ω) :
      ∃ B, M.mem B D ∧ ∀ X, M.mem X L → TailSub_d M ω B X := by
    obtain_dep ⟨i, _, B, ib, fit⟩ := common_level Z hw one seq levels size
      (fun X hx => ((law X).mp (sub X hx)).2)
    exact ⟨B, inc i B ib, fit⟩
  refine ⟨D, fun X h => ((spec X).mp h).1, ?_, ?_, ?_, lb⟩
  · intro X hx
    obtain_dep ⟨sub, i, Y, iy, tail⟩ := (law X).mp hx
    exact tail_infinite Z hw (levels i (seq.input_mem_of_pairMember iy) Y iy).1 sub tail
  · intro Y sub
    obtain_dep ⟨i, hi, iy⟩ := bij.2 Y ((power Y).mpr sub)
    obtain_dep ⟨X, _, ix⟩ := seq.2.2 i hi
    exact ⟨X, inc i X ix, (levels i hi X ix).2.1 Y iy⟩
  intro X hx Y hy k hk
  apply refine_pair Z hw (fun B h => ((law B).mp h).1) _ lb hx hy hk
  intro B h V sub tail
  obtain_dep ⟨i, Y, iy, yb⟩ := ((law B).mp h).2
  exact (law V).mpr ⟨sub, i, Y, iy,
    tail_trans Z hw ((power Y).mp (seq.output_mem_of_pairMember iy)) yb tail⟩

end PPoint

end InfinitaryCombinatorics.CountableSupport
