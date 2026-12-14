import MillerFan
import MillerLimits

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Forecast_d / forecast_m (ω A N H P Y) in M using I :=
  ⟪∃ t ∈ P, split_sat_l(ω, P, t) ∧ predict_sat_l(ω, A, N, H, P, t, Y)⟫

variable (M : Structure.{u}) in
set_predicate Colour_d / colour_m (A H C x Q) in M :=
  ⟪(x ∈ C → mark_sat_l(A, H, x, Q)) ∧ (¬ x ∈ C → off_sat_l(A, H, x, Q))⟫

variable (M : Structure.{u}) in
set_predicate Block_d / block_m (A H B C k i Q) in M :=
  ⟪∀ x ∈ B, k ∈ x → ¬ i ∈ x → colour_sat_l(A, H, C, x, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Preferred_d / preferred_m (ω A N H B C P t k) in M using I :=
  ⟪t ∈ P ∧ split_sat_l(ω, P, t) ∧
    ∀ i ∈ ω, ∃ m ∈ ω, i ∈ m ∧ ∃ w ∈ P, fseq_end_sat_l(ω, w, t, m) ∧
      ∃ Q ∈ N, narrow_sat_l(P, w, Q) ∧ block_sat_l(A, H, B, C, k, i, Q)⟫

variable {N H B C p : M.Domain}

def Favoured (I : kpair_convention_l.Interpretation M) (ω A N H B C P : M.Domain) : Prop :=
  ∃ t k, M.mem k ω ∧ Preferred_d I ω A N H B C P t k

theorem colour_down {P Q x} (sub : M.MemberSubset Q P) (h : Colour_d M A H C x P) :
    Colour_d M A H C x Q :=
  ⟨fun hx => mark_down sub (h.1 hx), fun hx => off_down sub (h.2 hx)⟩

/-- If a forecast is constant on a tail of B, arbitrary initial
blocks of this tail can be decided above arbitrarily large children. -/
theorem favour (hw : M.IsOmega ω) (sub : M.MemberSubset B ω) {Y}
    (forecast : Forecast_d pairs ω A N H p Y) {k} (hk : M.mem k ω)
    (tail : ∀ x, M.mem x B → M.mem k x → (M.mem x Y ↔ M.mem x C)) :
    Favoured pairs ω A N H B C p := by
  obtain_dep ⟨t, ht, split, guess⟩ := forecast
  refine ⟨t, k, hk, ht, split, fun i hi => ?_⟩
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨m, hm, im, w, wp, ext, Q, qn, nq, bits⟩ := guess j hj i hi
  refine ⟨m, hm, im, w, wp, ext, Q, qn, nq, fun x hx kx notLt => ?_⟩
  have xj : M.mem x j := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare x (sub x hx) i hi with eq | xi | ix
    · exact (ij x).mpr (Or.inr eq)
    · exact (ij x).mpr (Or.inl xi)
    exact (notLt ix).elim
  exact ⟨fun h => (bits x xj).1 ((tail x hx kx).mpr h),
    fun h => (bits x xj).2 (fun y => h ((tail x hx kx).mp y))⟩

/-- Two selection principles used in the Miller argument. For each
function only arbitrarily late gaps are required, not a rapid member. -/
structure Reservoir (I : kpair_convention_l.Interpretation M) (ω D : M.Domain) : Prop where
  big : ∀ X, M.mem X D → InfiniteReal_d M ω X
  common : ∀ L, M.CardinalLessOrEqual I L ω → (∀ Y, M.mem Y L → M.MemberSubset Y ω) →
    ∃ B, M.mem B D ∧ ∀ Y, M.mem Y L → ∃ n, M.mem n ω ∧
      ((∀ m, M.mem m B → M.mem n m → M.mem m Y) ∨
       (∀ m, M.mem m B → M.mem n m → ¬ M.mem m Y))
  gaps : ∀ B, M.mem B D → ∀ k, M.mem k ω → ∀ f, M.IsSetFunctionFromTo I f ω ω →
    ∃ X, M.mem X D ∧ M.MemberSubset X B ∧ (∀ z, M.mem z X → M.mem k z) ∧
      ∀ b, M.mem b ω → ∃ x, M.mem x ω ∧ M.mem b x ∧
        ∀ z, M.mem z X → M.mem x z → ∀ a, Entry_d M x a f → M.mem a z

variable (M : Structure.{u}) in
set_predicate Beyond_d / beyond_m (k x) in M := ⟪k ∈ x⟫

theorem sparse_tail (hw : M.IsOmega ω) (big : InfiniteReal_d M ω B) {k f} (hk : M.mem k ω)
    (fn : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ X, InfiniteReal_d M ω X ∧ M.MemberSubset X B ∧ (∀ x, M.mem x X → M.mem k x) ∧
      ∀ x, M.mem x X → ∀ y, M.mem y X → M.mem x y → ∀ a, Entry_d M x a f → M.mem a y := by
  let η := (Definable.nilEnv k).push k
  let φ : UnarySchema 1 := { code := closedₛ beyond_m (.bound 1) .newest }
  obtain_dep ⟨V, spec⟩ := ZF.separation_exists_d zf φ η B
  have law x : M.mem x V ↔ M.mem x B ∧ M.mem k x :=
    (spec x).trans (and_congr Iff.rfl (readₛ beyond_sat_l M (η.push x) (.bound 1) .newest))
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  have pool : Mathias.StemPool_d pairs ω o V := by
    refine ⟨fun x h => (empty x h).elim, fun x hx => big.1 x ((law x).mp hx).1,
      ZF.finite_empty_l pairs zf hw empty, fun i hi => ?_, fun x h => (empty x h).elim⟩
    obtain_dep ⟨j, hj, kj, ij⟩ := above_two Z hw hk hi
    obtain_dep ⟨x, hx, jx⟩ := big.2 j hj
    have tr := ((hw.isOrdinal kp).mem (big.1 x hx)).transitive j jx
    exact ⟨x, (law x).mpr ⟨hx, tr k kj⟩, tr i ij⟩
  obtain_dep ⟨X, hx, sub, gaps⟩ := Mathias.sparse_inclusive Z hw fn pool
  exact ⟨X, ⟨hx.2.1, hx.2.2.2.1⟩, fun x h => ((law x).mp (sub x h)).1,
    fun x h => ((law x).mp (sub x h)).2, fun x h y hy xy => (gaps x h y hy xy).2.2⟩

theorem all_reservoirs {D} (hw : M.IsOmega ω)
    (all : ∀ X, M.mem X D ↔ InfiniteReal_d M ω X) : Reservoir pairs ω D := by
  refine ⟨fun X => (all X).mp, fun L size _ => ?_, fun B bd k hk f fn => ?_⟩
  · obtain_dep ⟨Y, sub, big, hom⟩ := Mathias.countable_unsplit Z hw size
    exact ⟨Y, (all Y).mpr ⟨sub, big⟩, hom⟩
  obtain_dep ⟨X, inf, sub, tail, gaps⟩ := sparse_tail Z hw ((all B).mp bd) hk fn
  refine ⟨X, (all X).mpr inf, sub, tail, fun b hb => ?_⟩
  obtain_dep ⟨x, hx, bx⟩ := inf.2 b hb
  exact ⟨x, inf.1 x hx, bx, gaps x hx⟩

/-- First thin simultaneously for all forecasts. Either positive trees
are dense among the labels or one label has only negative refinements. -/
theorem preference_in {D} (pool : Reservoir pairs ω D)
    (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (dec : Deciding M ω A H N) (pn : M.mem p N) (count : M.CardinalLessOrEqual pairs N ω) :
    ∃ B C R, M.mem B D ∧ (C = ω ∨ ∀ x, ¬ M.mem x C) ∧ M.mem R N ∧
      M.MemberSubset R p ∧ ∀ P, M.mem P N → M.MemberSubset P R →
        ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B C Q := by
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf ω
  let η := ((((Definable.nilEnv H).push ω).push A).push N).push H
  let φ : BinarySchema 4 := {
    code := closedₛ forecast_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law P Y : φ.denote η P Y ↔ Forecast_d pairs ω A N H P Y :=
    readₛ forecast_sat_l pairs Z.1 ((η.push P).push Y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := N) (Y := W) (by
    intro P hp
    have tree := (pos.2.1 P).mp (dec.sub P hp)
    obtain_dep ⟨o, ho, _⟩ := tree.2.1
    obtain_dep ⟨t, ht, _, split⟩ := tree.2.2 o ho
    obtain_dep ⟨Y, sub, guess⟩ := predict Z hw dec hp split
    exact ⟨Y, (power Y).mpr sub, (law P Y).mpr ⟨t, ht, split, guess⟩⟩)
  obtain_dep ⟨L, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨B, bd, hom⟩ := pool.common L (small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran) (by
    intro Y hy
    obtain_dep ⟨P, py⟩ := (ran Y).mp hy
    exact (power Y).mp (fn.output_mem_of_pairMember py))
  have sub := (pool.big B bd).1
  by_cases yes : ∀ P, M.mem P N → M.MemberSubset P p →
      ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B ω Q
  · exact ⟨B, ω, p, bd, Or.inl rfl, pn, fun _ h => h, yes⟩
  obtain_dep ⟨R, h⟩ := Classical.not_forall.mp yes
  obtain_dep ⟨rn, h⟩ := Classical.not_imp.mp h
  obtain_dep ⟨rp, none⟩ := Classical.not_imp.mp h
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  refine ⟨B, o, R, bd, Or.inr empty, rn, rp, fun P hp pr => ?_⟩
  obtain_dep ⟨Y, _, py⟩ := fn.2.2 P hp
  have forecast := (law P Y).mp (pick P Y py)
  obtain_dep ⟨k, hk, tail⟩ := hom Y ((ran Y).mpr ⟨P, py⟩)
  rcases tail with all | no
  · exact (none ⟨P, hp, pr, favour Z hw sub forecast hk
      (fun x hx kx => ⟨fun _ => sub x hx, fun _ => all x hx kx⟩)⟩).elim
  exact ⟨P, hp, fun _ h => h, favour Z hw sub forecast hk
    (fun x hx kx => ⟨fun h => (no x hx kx h).elim, fun h => (empty x h).elim⟩)⟩

theorem preference (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (dec : Deciding M ω A H N) (pn : M.mem p N) (count : M.CardinalLessOrEqual pairs N ω) :
    ∃ B C R, InfiniteReal_d M ω B ∧ (C = ω ∨ ∀ x, ¬ M.mem x C) ∧ M.mem R N ∧
      M.MemberSubset R p ∧ ∀ P, M.mem P N → M.MemberSubset P R →
        ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B C Q := by
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨D, all, _⟩ := full_families Z hw power
  obtain_dep ⟨B, C, R, bd, rest⟩ := preference_in Z (all_reservoirs Z hw all) hw pos dec pn count
  exact ⟨B, C, R, (all B).mp bd, rest⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
