import MillerSplitter

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate ManyRows_d / manyRows_m (ω Y) in M :=
  ⟪∀ j ∈ ω, ∀ i ∈ ω, ∃ m ∈ ω, i ∈ m ∧ entry_sat_l(j, m, Y)⟫

variable (M : Structure.{u}) in
set_predicate RowColours_d / rowColours_m (ω Y X) in M :=
  ⟪∀ j ∈ ω, ∀ i ∈ ω,
    (∃ m ∈ ω, i ∈ m ∧ m ∈ X ∧ entry_sat_l(j, m, Y)) ∧
    (∃ m ∈ ω, i ∈ m ∧ ¬ m ∈ X ∧ entry_sat_l(j, m, Y))⟫

/- Y codes a sequence of infinite sets by its rows on ω × ω.
The quantifier on the splitter precedes both row and threshold. -/
variable (M : Structure.{u}) in
set_predicate OmegaSplit_d / omegaSplit_m (ω B) in M :=
  ⟪(∀ X ∈ B, X ⊆ ω) ∧
    ∀ Y, manyRows_sat_l(ω, Y) → ∃ X ∈ B, rowColours_sat_l(ω, Y, X)⟫

variable {ω B : M.Domain}

include Z in
theorem OmegaSplit_d.splitting (h : OmegaSplit_d M ω B) : SplittingFamily M ω B := by
  refine ⟨h.1, fun Y sub big => ?_⟩
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω Y
  have edge j m (hj : M.mem j ω) : Entry_d M j m W ↔ M.mem m Y := by
    constructor
    · rintro ⟨p, jp, pw⟩
      obtain_dep ⟨a, _, b, hb, ab⟩ := (prod p).mp pw
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M jp ab
      exact hb
    intro hm
    obtain_dep ⟨p, pair⟩ := (pairs).total j m
    exact ⟨p, pair, (prod p).mpr ⟨j, hj, m, hm, pair⟩⟩
  obtain_dep ⟨X, hx, split⟩ := h.2 W (by
    intro j hj i hi
    obtain_dep ⟨m, my, im⟩ := big i hi
    exact ⟨m, sub m my, im, (edge j m hj).mpr my⟩)
  refine ⟨X, hx, fun i hi => ?_⟩
  obtain_dep ⟨⟨m, _, im, mx, em⟩, n, _, ni, nx, en⟩ := split i hi i hi
  exact ⟨⟨m, (edge i m hi).mp em, im, mx⟩, n, (edge i n hi).mp en, ni, nx⟩

variable (M : Structure.{u}) in
set_predicate SplitSlot_d / splitSlot_m (J I R k m) in M :=
  ⟪∀ a ∈ I, entry_sat_l(a, k, J) → entry_sat_l(a, m, R)⟫

/-- Reindex by an injection, filling every unused row with ω. -/
theorem OmegaSplit_d.indexed (hw : M.IsOmega ω) (h : OmegaSplit_d M ω B)
    {I R} (count : M.CardinalLessOrEqual pairs I ω)
    (big : ∀ a, M.mem a I → ∀ i, M.mem i ω → ∃ m, M.mem m ω ∧ M.mem i m ∧ Entry_d M a m R) :
    ∃ X, M.mem X B ∧ ∀ a, M.mem a I → ∀ i, M.mem i ω →
      (∃ m, M.mem m ω ∧ M.mem i m ∧ M.mem m X ∧ Entry_d M a m R) ∧
      (∃ m, M.mem m ω ∧ M.mem i m ∧ ¬ M.mem m X ∧ Entry_d M a m R) := by
  obtain_dep ⟨J, inj⟩ := count
  let η := (((Definable.nilEnv J).push J).push I).push R
  let φ : BinarySchema 3 := { code := closedₛ splitSlot_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law k m : φ.denote η k m ↔ SplitSlot_d M J I R k m :=
    readₛ splitSlot_sat_l M Z.1 ((η.push k).push m) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η ω ω
  obtain_dep ⟨X, xb, split⟩ := h.2 Y (by
    intro k hk i hi
    by_cases hit : ∃ a, M.mem a I ∧ Entry_d M a k J
    · obtain_dep ⟨a, ha, ak⟩ := hit
      obtain_dep ⟨m, hm, im, am⟩ := big a ha i hi
      exact ⟨m, hm, im, (edge k m).mpr ⟨hk, hm, (law k m).mpr
        (fun b _ bk => inj.2 a b k ak bk ▸ am)⟩⟩
    obtain_dep ⟨m, s, hm⟩ := hw.1.2 i hi
    exact ⟨m, hm, s.predecessor_mem, (edge k m).mpr ⟨hk, hm,
      (law k m).mpr (fun a ha ak => (hit ⟨a, ha, ak⟩).elim)⟩⟩)
  refine ⟨X, xb, fun a ha i hi => ?_⟩
  obtain_dep ⟨k, hk, ak⟩ := inj.1.2.2 a ha
  obtain_dep ⟨⟨m, hm, im, mx, km⟩, n, hn, ni, nx, kn⟩ := split k hk i hi
  exact ⟨⟨m, hm, im, mx, (law k m).mp ((edge k m).mp km).2.2 a ha ak⟩,
    n, hn, ni, nx, (law k n).mp ((edge k n).mp kn).2.2 a ha ak⟩

variable (M : Structure.{u}) in
set_predicate RowSet_d / rowSet_m (ω Y j S) in M :=
  ⟪∀ m, m ∈ S ↔ m ∈ ω ∧ entry_sat_l(j, m, Y)⟫

include Z in
theorem omega_split_power (hw : M.IsOmega ω) (power : M.IsPowerSetOf B ω) :
    OmegaSplit_d M ω B := by
  refine ⟨fun X => (power X).mp, fun Y big => ?_⟩
  let η := ((Definable.nilEnv Y).push ω).push Y
  let φ : BinarySchema 2 := { code := closedₛ rowSet_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j S : φ.denote η j S ↔ RowSet_d M ω Y j S :=
    readₛ rowSet_sat_l M Z.1 ((η.push j).push S) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := B) (by
    intro j hj
    let ψ : UnarySchema 3 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
    obtain_dep ⟨S, cut⟩ := ZF.separation_exists_d zf ψ (η.push j) ω
    exact ⟨S, (power S).mpr (fun m hm => ((cut m).mp hm).1), (read j S).mpr
      (fun m => (cut m).trans (and_congr Iff.rfl
        (readₛ entry_sat_l M Z.1 ((η.push j).push m) (.bound 1) .newest (.bound 2))))⟩)
  obtain_dep ⟨C, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨κ, one⟩ := ZF.exists_hartogsNumber zf pairs ω
  have ord := hw.isOrdinal kp
  have size : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have no := reaping_lower Z hw one.1 (countable_bounds Z hw one) ((one.2 ω ord).mpr size)
    (small_range Z ord size fn.1 fn.2.1 ran)
  apply Classical.byContradiction
  intro fail
  apply no
  constructor
  · intro S hs
    obtain_dep ⟨j, js⟩ := (ran S).mp hs
    refine ⟨(power S).mp (fn.output_mem_of_pairMember js), fun i hi => ?_⟩
    obtain_dep ⟨m, hm, im, jm⟩ := big j (fn.input_mem_of_pairMember js) i hi
    exact ⟨m, ((read j S).mp (law j S js) m).mpr ⟨hm, jm⟩, im⟩
  intro X sub
  apply Classical.byContradiction
  intro all
  apply fail
  refine ⟨X, (power X).mpr sub, fun j hj i hi => ?_⟩
  obtain_dep ⟨S, _, js⟩ := fn.2.2 j hj
  have split : Split_d M ω S X := Classical.byContradiction (fun h => all ⟨S, (ran S).mpr ⟨j, js⟩, h⟩)
  have row := (read j S).mp (law j S js)
  obtain_dep ⟨⟨m, ms, im, mx⟩, n, ns, ni, nx⟩ := split i hi
  exact ⟨⟨m, ((row m).mp ms).1, im, mx, ((row m).mp ms).2⟩,
    n, ((row n).mp ns).1, ni, nx, ((row n).mp ns).2⟩

end InfinitaryCombinatorics.CountableSupport
