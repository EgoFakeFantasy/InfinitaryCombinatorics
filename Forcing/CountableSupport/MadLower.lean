import ReapingSentence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate MeetsInf_d / meetsInf_m (w x y) in M :=
  ⟪∀ n ∈ w, ∃ m ∈ x, m ∈ y ∧ n ∈ m⟫

/- An *infinite* maximal almost disjoint family on the model's own ω.
The first conjunct excludes all finite maximal partitions. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate MadFamily_d / madFamily_m (w A) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(w, A) ∧
    (∀ x ∈ A, infiniteReal_sat_l(w, x)) ∧
    (∀ x ∈ A, ∀ y ∈ A, meetsInf_sat_l(w, x, y) → Formula.satisfies_extensionalEq_iff_eq(x, y)) ∧
    ∀ X, infiniteReal_sat_l(w, X) → ∃ y ∈ A, meetsInf_sat_l(w, X, y)⟫

variable (M : Structure.{u}) in
set_predicate OverlapCut_d / overlapCut_m (J a i t) in M :=
  ⟪∀ b, entry_sat_l(i, b, J) → ¬ Formula.satisfies_extensionalEq_iff_eq(a, b) →
    ∀ m ∈ a, m ∈ b → ¬ t ∈ m⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate OverlapGraph_d / overlapGraph_m (w J a f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, w, w) ∧
    ∀ i t, entry_sat_l(i, t, f) → overlapCut_sat_l(J, a, i, t)⟫

variable (M : Structure.{u}) in
set_predicate BeyondRow_d / beyondRow_m (J h i x) in M :=
  ⟪i ∈ x ∧ (∀ b, entry_sat_l(i, b, J) → x ∈ b) ∧
    ∀ t, entry_sat_l(i, t, h) → t ∈ x⟫

namespace Mad
variable {w A J : M.Domain}

/-- Each member has an internal function bounding its overlaps with all
other rows of the sequence. -/
theorem overlap_graph (h : MadFamily_d pairs w A)
    (seq : M.IsSetFunctionFromTo pairs J w A) {a} (ha : M.mem a A) :
    ∃ f, OverlapGraph_d pairs w J a f := by
  let η := ((Definable.nilEnv J).push J).push a
  let φ : BinarySchema 2 := {
    code := closedₛ overlapCut_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i t : φ.denote η i t ↔ OverlapCut_d M J a i t :=
    readₛ overlapCut_sat_l M Z.1 ((η.push i).push t) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨b, hb, ib⟩ := seq.2.2 i hi
    by_cases eq : a = b
    · exact ⟨i, hi, (read i i).mpr (fun c ic ne => (ne (eq.trans (seq.1.2 i b c ib ic))).elim)⟩
    have no : ¬ MeetsInf_d M w a b := fun hit => eq (h.2.2.1 a ha b hb hit)
    obtain_dep ⟨t, bad⟩ := Classical.not_forall.mp no
    obtain_dep ⟨ht, cut⟩ := Classical.not_imp.mp bad
    refine ⟨t, ht, (read i t).mpr (fun c ic _ m ma mc tm => ?_)⟩
    exact cut ⟨m, ma, (seq.1.2 i c b ic ib) ▸ mc, tm⟩)
  exact ⟨f, fn, fun i t it => (read i t).mp (pick i t it)⟩

private theorem escape_graph (hw : M.IsOmega w)
    (rows : ∀ b, M.mem b A → InfiniteReal_d M w b)
    (seq : M.IsSetFunctionFromTo pairs J w A) {g} (hg : M.IsSetFunctionFromTo pairs g w w) :
    ∃ X, M.IsSetFunctionFromTo pairs X w w ∧ ∀ i x, Entry_d M i x X → BeyondRow_d M J g i x := by
  let η := ((Definable.nilEnv J).push J).push g
  let φ : BinarySchema 2 := {
    code := closedₛ beyondRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i x : φ.denote η i x ↔ BeyondRow_d M J g i x :=
    readₛ beyondRow_sat_l M Z.1 ((η.push i).push x) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨b, hb, ib⟩ := seq.2.2 i hi
    obtain_dep ⟨t, ht, it⟩ := hg.2.2 i hi
    have ub := rows b hb
    have large : ∃ x, M.mem x b ∧ M.mem i x ∧ M.mem t x := by
      rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi t ht with eq | lt | gt
      · obtain_dep ⟨x, bx, ix⟩ := ub.2 i hi
        exact ⟨x, bx, ix, Z.1.eq_of_same_members i t eq ▸ ix⟩
      · obtain_dep ⟨x, bx, tx⟩ := ub.2 t ht
        exact ⟨x, bx, ((hw.isOrdinal kp).mem (ub.1 x bx)).transitive t tx i lt, tx⟩
      · obtain_dep ⟨x, bx, ix⟩ := ub.2 i hi
        exact ⟨x, bx, ix, ((hw.isOrdinal kp).mem (ub.1 x bx)).transitive i ix t gt⟩
    obtain_dep ⟨x, bx, ix, tx⟩ := large
    exact ⟨x, ub.1 x bx, (read i x).mpr ⟨ix, fun c ic => seq.1.2 i b c ib ic ▸ bx,
      fun u iu => hg.1.2 i t u it iu ▸ tx⟩⟩)
  exact ⟨X, fn, fun i x ix => (read i x).mp (pick i x ix)⟩

/-- The range works simultaneously against every member whose overlap
function is dominated by g. No maximality assumption is needed here. -/
theorem escaping_range (hw : M.IsOmega w)
    (rows : ∀ b, M.mem b A → InfiniteReal_d M w b)
    (seq : M.IsSetInjectionFromTo pairs J w A) {g} (hg : M.IsSetFunctionFromTo pairs g w w) :
    ∃ Y, InfiniteReal_d M w Y ∧ ∀ a, M.mem a A → MeetsInf_d M w Y a →
      ∀ f, OverlapGraph_d pairs w J a f → ¬ LeStar M w f g := by
  obtain_dep ⟨X, xf, xp⟩ := escape_graph Z hw rows seq.1 hg
  obtain_dep ⟨Y, image⟩ := ZF.exists_range_of_setFunction zf pairs xf.1 xf.2.1
  have big : InfiniteReal_d M w Y := by
    constructor
    · intro x hx
      obtain_dep ⟨i, ix⟩ := (image x).mp hx
      exact xf.output_mem_of_pairMember ix
    intro i hi
    obtain_dep ⟨x, _, ix⟩ := xf.2.2 i hi
    exact ⟨x, (image x).mpr ⟨i, ix⟩, (xp i x ix).1⟩
  refine ⟨Y, big, ?_⟩
  rintro a _ many f ⟨ff, fp⟩ ⟨n, hn, bound⟩
  have ωord := hw.isOrdinal kp
  have cutoff : ∃ j, M.mem j w ∧ (n = j ∨ M.mem n j) ∧
      ∀ i, M.mem j i → ¬ Entry_d M i a J := by
    by_cases used : ∃ i, Entry_d M i a J
    · obtain_dep ⟨i, ia⟩ := used
      have hi := seq.1.input_mem_of_pairMember ia
      have avoid j (ij : i = j ∨ M.mem i j) :
          ∀ k, M.mem j k → ¬ Entry_d M k a J := by
        intro k jk ka
        have eq := seq.2 k i a ka ia
        subst k
        rcases ij with rfl | ij
        · exact KP.mem_irrefl_d kp i jk
        · exact KP.mem_irrefl_d kp i ((ωord.mem hi).transitive j jk i ij)
      rcases ωord.wellOrder.linear.compare n hn i hi with eq | ni | in'
      · exact ⟨i, hi, Or.inl (Z.1.eq_of_same_members n i eq), avoid i (Or.inl rfl)⟩
      · exact ⟨i, hi, Or.inr ni, avoid i (Or.inl rfl)⟩
      · exact ⟨n, hn, Or.inl rfl, avoid n (Or.inr in')⟩
    exact ⟨n, hn, Or.inl rfl, fun i _ ia => used ⟨i, ia⟩⟩
  obtain_dep ⟨j, hj, nj, late⟩ := cutoff
  obtain_dep ⟨u, hu, init⟩ := ZF.omega_prefix_bound_l zf hw xf hj
  obtain_dep ⟨x, hx, xa, ux⟩ := many u hu
  obtain_dep ⟨i, ix⟩ := (image x).mp hx
  have hi := xf.input_mem_of_pairMember ix
  have ji : M.mem j i := by
    rcases ωord.wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact (KP.mem_irrefl_d kp x ((ωord.mem (big.1 x hx)).transitive u ux x
        (init i x (Or.inr (Z.1.eq_of_same_members i j eq)) ix))).elim
    · exact (KP.mem_irrefl_d kp x ((ωord.mem (big.1 x hx)).transitive u ux x
        (init i x (Or.inl lt) ix))).elim
    · exact gt
  have ni : M.mem n i := nj.elim (fun eq => eq.symm ▸ ji)
    (fun lt => (ωord.mem hi).transitive j ji n lt)
  obtain_dep ⟨b, _, ib⟩ := seq.1.2.2 i hi
  obtain_dep ⟨t, _, it⟩ := ff.2.2 i hi
  obtain_dep ⟨v, _, iv⟩ := hg.2.2 i hi
  have vx := (xp i x ix).2.2 v iv
  have tx : M.mem t x := (bound i hi ni t v it iv).elim (fun eq => eq.symm ▸ vx)
    (fun tv => (ωord.mem (big.1 x hx)).transitive v vx t tv)
  exact fp i t it b ib (fun eq => late i ji (eq.symm ▸ ib)) x xa ((xp i x ix).2.1 b ib) tx

/-- Internal 𝔟 ≤ 𝔞. For each member, bound its intersections with the
other rows of an internal injective sequence in the family. A common
eventual bound gives an infinite range which cannot meet any member
infinitely often, including a member of the sequence itself. -/
theorem unbounded_of_mad {μ} (hw : M.IsOmega w) (ord : M.IsOrdinal μ)
    (size : M.CardinalLessOrEqual pairs A μ) (h : MadFamily_d pairs w A) :
    ∃ B, M.CardinalLessOrEqual pairs B μ ∧ UnboundedFamily pairs w B := by
  obtain_dep ⟨J, seq⟩ := h.1
  obtain_dep ⟨H, space⟩ := ZF.exists_functionSpace zf pairs w w
  let η := ((Definable.nilEnv w).push w).push J
  let φ : BinarySchema 2 := {
    code := closedₛ overlapGraph_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read a f : φ.denote η a f ↔ OverlapGraph_d pairs w J a f :=
    readₛ overlapGraph_sat_l pairs Z.1 ((η.push a).push f) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := A) (Y := H) (by
    intro a ha
    obtain_dep ⟨f, fg⟩ := overlap_graph Z h seq.1 ha
    exact ⟨f, (space f).mpr fg.1, (read a f).mpr fg⟩)
  obtain_dep ⟨B, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨B, small_range Z ord size fn.1 fn.2.1 ran, ?_, fun g hg => ?_⟩
  · intro f hf
    obtain_dep ⟨a, af⟩ := (ran f).mp hf
    exact (space f).mp (fn.output_mem_of_pairMember af)
  obtain_dep ⟨Y, big, escapes⟩ := escaping_range Z hw h.2.1 seq hg
  obtain_dep ⟨a, ha, many⟩ := h.2.2.2 Y big
  obtain_dep ⟨f, _, af⟩ := fn.2.2 a ha
  exact ⟨f, (ran f).mpr ⟨a, af⟩, escapes a ha many f ((read a f).mp (pick a f af))⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
