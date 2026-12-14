import MathiasExact

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate ReapingFamily / reapingFamily_m (w A) in M :=
  ⟪(∀ Y ∈ A, infiniteReal_sat_l(w, Y)) ∧
    ∀ X, X ⊆ w → ∃ Y ∈ A, ¬ split_sat_l(w, Y, X)⟫

variable {w ν : M.Domain}

/-- The later-point selectors of a reaping family form an unbounded
family of at most the same size. Compose a proposed non-strict bound
with a later-point selector on ω before cutting intervals. -/
theorem unbounded_of_reaping (hw : M.IsOmega w) (ord : M.IsOrdinal ν)
    {A} (size : M.CardinalLessOrEqual pairs A ν) (reap : ReapingFamily M w A) :
    ∃ B, M.CardinalLessOrEqual pairs B ν ∧ UnboundedFamily pairs w B := by
  obtain_dep ⟨H, space⟩ := ZF.exists_functionSpace zf pairs w w
  let η := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := { code := closedₛ laterPoint_m (.bound 2) (.bound 1) .newest }
  have read Y f : φ.denote η Y f ↔ LaterPoint_d pairs w Y f :=
    readₛ laterPoint_sat_l pairs Z.1 ((η.push Y).push f) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := A) (Y := H) (by
    intro Y hy
    obtain_dep ⟨f, sel⟩ := later_point Z (reap.1 Y hy)
    exact ⟨f, (space f).mpr sel.1, (read Y f).mpr sel⟩)
  obtain_dep ⟨B, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have all : ∀ f, M.mem f B → M.IsSetFunctionFromTo pairs f w w := by
    intro f hf
    obtain_dep ⟨Y, yf⟩ := (ran f).mp hf
    exact (space f).mp (fn.output_mem_of_pairMember yf)
  refine ⟨B, small_range Z ord size fn.1 fn.2.1 ran, all, fun h hh => ?_⟩
  have big : InfiniteReal_d M w w := by
    refine ⟨fun _ m => m, fun n hn => ?_⟩
    obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
    exact ⟨m, hm, succ.predecessor_mem⟩
  obtain_dep ⟨u, fu, up⟩ := later_point Z big
  obtain_dep ⟨g, hg, comp⟩ := ZF.exists_compositionFunction zf pairs hh fu
  obtain_dep ⟨X, sub, split⟩ := cutter Z hw hg
  obtain_dep ⟨Y, hy, no⟩ := reap.2 X sub
  obtain_dep ⟨f, _, yf⟩ := fn.2.2 Y hy
  obtain ⟨fw, pick⟩ := (read Y f).mp (law Y f yf)
  refine ⟨f, (ran f).mpr ⟨Y, yf⟩, ?_⟩
  rintro ⟨n, hn, bound⟩
  apply no
  refine split f Y fw ⟨n, hn, ?_⟩ pick
  intro i hi ni x y ix iy
  obtain_dep ⟨_, a, ia, ay⟩ := (comp i y).mp iy
  have lt := up a y ay
  rcases bound i hi ni x a ix ia with eq | xa
  · exact eq.symm ▸ lt.1
  · exact ((hw.isOrdinal kp).mem lt.2).transitive a lt.1 x xa

/-- A single function bounding all the later-point selectors yields a
single splitter, by the same spaced-interval construction as for 𝔰 ≤ 𝔡. -/
theorem reaping_lower (hw : M.IsOmega w) (ord : M.IsOrdinal ν)
    (lower : SmallBounded pairs w ν) {μ A} (lt : M.mem μ ν)
    (size : M.CardinalLessOrEqual pairs A μ) : ¬ ReapingFamily M w A := by
  intro reap
  obtain_dep ⟨B, small, all, unb⟩ := unbounded_of_reaping Z hw (ord.mem lt) size reap
  obtain_dep ⟨g, hg, bound⟩ := lower μ B lt small all
  obtain_dep ⟨f, hf, no⟩ := unb g hg
  exact no (Strict_d.le (bound f hf))

variable (M : Structure.{u}) in
set_predicate ReapStage_d / reapStage_m (w F C G a Y) in M :=
  ⟪infiniteReal_sat_l(w, Y) ∧ ∀ X, X ⊆ w → atStage_sat_l(w, F, C, G, X, a) →
    ¬ split_sat_l(w, Y, X)⟫

/-- One unsplit real for each member of a cofinal set suffices. All
choices are made inside the final model, including the cofinal set. -/
theorem reaping_upper {F C G γ} (cf : M.IsCofinality pairs ν γ)
    (stage : ∀ a, M.mem a γ → ∃ Y, ReapStage_d M w F C G a Y)
    (read : ∀ X, M.MemberSubset X w → ∃ i, M.mem i γ ∧
      ∀ a, M.mem a γ → M.mem i a → AtStage_d M w F C G X a) :
    ∃ A, M.CardinalLessOrEqual pairs A ν ∧ ReapingFamily M w A := by
  obtain_dep ⟨D, small, sub, sup⟩ := cofinal_range Z cf
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf w
  let η := ((((Definable.nilEnv w).push w).push F).push C).push G
  let φ : BinarySchema 4 := {
    code := closedₛ reapStage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law a Y : φ.denote η a Y ↔ ReapStage_d M w F C G a Y :=
    readₛ reapStage_sat_l M Z.1 ((η.push a).push Y) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := D) (Y := P) (by
    intro a ha
    obtain_dep ⟨Y, hy⟩ := stage a (sub a ha)
    exact ⟨Y, (power Y).mpr hy.1.1, (law a Y).mpr hy⟩)
  obtain_dep ⟨A, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨A, small_range Z cf.1.1 small fn.1 fn.2.1 range, ?_, ?_⟩
  · intro Y hy
    obtain_dep ⟨a, ay⟩ := (range Y).mp hy
    exact ((law a Y).mp (pick a Y ay)).1
  intro X xw
  obtain_dep ⟨i, hi, after⟩ := read X xw
  obtain_dep ⟨a, ha, ia⟩ := (sup i).mp hi
  obtain_dep ⟨Y, _, ay⟩ := fn.2.2 a ha
  exact ⟨Y, (range Y).mpr ⟨a, ay⟩, ((law a Y).mp (pick a Y ay)).2 X xw (after a (sub a ha) ia)⟩

end InfinitaryCombinatorics.CountableSupport
