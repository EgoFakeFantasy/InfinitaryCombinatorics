import OmegaSplit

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

variable (M : Structure.{u}) in
set_predicate RowMark_d / rowMark_m (A H j m Q) in M :=
  ⟪∃ P ∈ A, Q ⊆ P ∧ ∃ a, kpair_sat_l(a, j, m) ∧ entry_sat_l(a, P, H)⟫

variable (M : Structure.{u}) in
set_predicate Far_d / far_m (ω A H j i P Q) in M :=
  ⟪Q ⊆ P ∧ ∃ m ∈ ω, i ∈ m ∧ rowMark_sat_l(A, H, j, m, Q)⟫

variable (M : Structure.{u}) in
set_predicate Index_d / index_m (J j i k) in M :=
  ⟪∃ a, kpair_sat_l(a, j, i) ∧ entry_sat_l(a, k, J)⟫

variable (M : Structure.{u}) in
set_predicate PickRow_d / pickRow_m (ω A H J k P Q) in M :=
  ⟪∀ j i, index_sat_l(J, j, i, k) → far_sat_l(ω, A, H, j, i, P, Q)⟫

variable {N H p J : M.Domain}

def Schedule (M : Structure.{u}) (ω J : M.Domain) : Prop :=
  (∀ j i, M.mem j ω → M.mem i ω → ∃ k, M.mem k ω ∧ Index_d M J j i k) ∧
  (∀ j i k, Index_d M J j i k → M.mem j ω ∧ M.mem i ω ∧
    ∀ a b, Index_d M J a b k → j = a ∧ i = b)

include Z in
theorem schedule (hw : M.IsOmega ω) : ∃ J, Schedule M ω J := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  have small : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨F, inj⟩ := ZF.countable_product_l pairs zf hw small small prod
  refine ⟨F, fun j i hj hi => ?_, ?_⟩
  · obtain_dep ⟨p, jp⟩ := (pairs).total j i
    obtain_dep ⟨k, hk, pk⟩ := inj.1.2.2 p ((prod p).mpr ⟨j, hj, i, hi, jp⟩)
    exact ⟨k, hk, p, jp, pk⟩
  rintro j i k ⟨p, jp, pk⟩
  obtain_dep ⟨a, ha, b, hb, ab⟩ := (prod p).mp (inj.1.input_mem_of_pairMember pk)
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M jp ab
  refine ⟨ha, hb, ?_⟩
  rintro x y ⟨q, xy, qk⟩
  exact kpair_injective_l M jp ((inj.2 q p k qk pk) ▸ xy)

theorem row_options (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (hp : M.mem p A) (sch : Schedule M ω J)
    (many : ∀ P, M.mem P A → M.MemberSubset P p → ∀ j, M.mem j ω →
      ∀ i, M.mem i ω → ∃ Q, M.mem Q A ∧ Far_d M ω A H j i P Q) :
    ∃ N, M.mem p N ∧ M.MemberSubset N A ∧ M.CardinalLessOrEqual pairs N ω ∧
      (∀ P, M.mem P N → ∀ w, M.mem w P → ∃ Q, M.mem Q N ∧ Narrow_d M P w Q) ∧
      ∀ P, M.mem P N → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
        ∃ Q, M.mem Q N ∧ Far_d M ω A H j i P Q := by
  let ρ := ((((Definable.nilEnv p).push ω).push A).push H).push J
  let ψ : UnarySchema (4+1+2) := {
    code := closedₛ pickRow_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest }
  have mark k P Q : ψ.denote (((ρ.push k).push P).push p) Q ↔ PickRow_d M ω A H J k P Q :=
    readₛ pickRow_sat_l M Z.1 ((((ρ.push k).push P).push p).push Q)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨N, pn, sub, count, cones, pick⟩ := options_for Z hw pos hp ψ ρ (by
    intro P pa pp k hk
    by_cases used : ∃ j i, Index_d M J j i k
    · obtain_dep ⟨j, i, ji⟩ := used
      obtain ⟨hj, hi, unique⟩ := sch.2 j i k ji
      obtain_dep ⟨Q, qa, far⟩ := many P pa pp j hj i hi
      refine ⟨Q, qa, far.1, (mark k P Q).mpr (fun a b ab => ?_)⟩
      obtain ⟨rfl, rfl⟩ := unique a b ab
      exact far
    exact ⟨P, pa, fun _ h => h, (mark k P P).mpr (fun j i ji => (used ⟨j, i, ji⟩).elim)⟩)
  refine ⟨N, pn, sub, count, cones, fun P hP j hj i hi => ?_⟩
  obtain_dep ⟨k, hk, ji⟩ := sch.1 j i hj hi
  obtain_dep ⟨Q, qn, hq⟩ := pick P hP k hk
  exact ⟨Q, qn, (mark k P Q).mp hq j i ji⟩

variable (M : Structure.{u}) in
set_predicate Available_d / available_m (A N H a m) in M :=
  ⟪∃ P j, kpair_sat_l(a, P, j) ∧ ∃ Q ∈ N, Q ⊆ P ∧ rowMark_sat_l(A, H, j, m, Q)⟫

/-- The old family supplies one colour set for every label and row.
The possibilities are computed in the ground model before fusion. -/
theorem colour_rows {B} (hw : M.IsOmega ω) (split : OmegaSplit_d M ω B)
    (count : M.CardinalLessOrEqual pairs N ω)
    (many : ∀ P, M.mem P N → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
      ∃ Q, M.mem Q N ∧ Far_d M ω A H j i P Q) :
    ∃ X, M.mem X B ∧ ∀ P, M.mem P N → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
      (∃ m, M.mem m ω ∧ M.mem i m ∧ M.mem m X ∧
        ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ RowMark_d M A H j m Q) ∧
      (∃ m, M.mem m ω ∧ M.mem i m ∧ ¬ M.mem m X ∧
        ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ RowMark_d M A H j m Q) := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs N ω
  have size : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have small := ZF.countable_product_l pairs zf hw count size prod
  let η := (((Definable.nilEnv H).push A).push N).push H
  let φ : BinarySchema 3 := { code := closedₛ available_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law a m : φ.denote η a m ↔ Available_d M A N H a m :=
    readₛ available_sat_l M Z.1 ((η.push a).push m) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η ω W
  obtain_dep ⟨X, xb, all⟩ := OmegaSplit_d.indexed Z hw split (R := R) small (by
    intro a ha i hi
    obtain_dep ⟨P, hp, j, hj, pair⟩ := (prod a).mp ha
    obtain_dep ⟨Q, hq, qp, m, hm, im, hit⟩ := many P hp j hj i hi
    exact ⟨m, hm, im, (edge a m).mpr ⟨ha, hm, (law a m).mpr ⟨P, j, pair, Q, hq, qp, hit⟩⟩⟩)
  refine ⟨X, xb, fun P hp j hj i hi => ?_⟩
  obtain_dep ⟨a, pair⟩ := (pairs).total P j
  have decode m (am : Entry_d M a m R) :
      ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ RowMark_d M A H j m Q := by
    obtain_dep ⟨L, k, lk, hit⟩ := (law a m).mp ((edge a m).mp am).2.2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair lk
    exact hit
  obtain_dep ⟨⟨m, hm, im, mx, am⟩, n, hn, ni, nx, an⟩ :=
    all a ((prod a).mpr ⟨P, hp, j, hj, pair⟩) i hi
  exact ⟨⟨m, hm, im, mx, decode m am⟩, n, hn, ni, nx, decode n an⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
