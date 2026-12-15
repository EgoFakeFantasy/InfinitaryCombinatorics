import RequestObstruction
import MillerRowMarks

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open Miller

variable (M : Structure.{u}) in
set_predicate RowHit_d / rowHit_m (H j m r) in M :=
  ⟪∃ a, kpair_sat_l(a, j, m) ∧ entry_sat_l(a, r, H)⟫

variable (M : Structure.{u}) in
set_predicate SplitTask_d / splitTask_m (ω H V p X J k r) in M :=
  ⟪entry_sat_l(r, p, V) ∧ ∀ j i, index_sat_l(J, j, i, k) →
    (∃ m ∈ ω, i ∈ m ∧ m ∈ X ∧ rowHit_sat_l(H, j, m, r)) ∧
    (∃ m ∈ ω, i ∈ m ∧ ¬ m ∈ X ∧ rowHit_sat_l(H, j, m, r))⟫

variable (M : Structure.{u}) in
set_predicate Unsplit_d / unsplit_m (ω A Y) in M :=
  ⟪manyRows_sat_l(ω, Y) ∧ ∀ X ∈ A, ¬ rowColours_sat_l(ω, Y, X)⟫

variable {ω A b δ F T γ D V H K p J X W : M.Domain}

theorem split_graph (ω D H V p X J : M.Domain) :
    ∃ E C, M.IsSetFunctionFromTo pairs E ω C ∧
      ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ SplitTask_d M ω H V p X J k r := by
  let η := ((((((Definable.nilEnv ω).push ω).push H).push V).push p).push X).push J
  let φ : BinarySchema 6 := {
    code := closedₛ splitTask_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  exact request_graph Z φ η ω D _ (fun k r =>
    readₛ splitTask_sat_l M Z.1 ((η.push k).push r) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)

include Z in
/-- A name forced to have infinite rows gives unbounded options
below every refinement, with the same positive decision table. -/
theorem row_options_below (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : Cond_order_d M D V D) (hp : M.mem p D)
    (bits : Bits M W D V H K)
    (many : ∀ U, Generic_d M D V D U → U p → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
      ∃ m, M.mem m ω ∧ M.mem i m ∧ ∃ r, U r ∧ RowHit_d M H j m r) :
    ∀ q, M.mem q D → Entry_d M q p V → ∀ j, M.mem j ω → ∀ i, M.mem i ω →
      ∃ r, M.mem r D ∧ Entry_d M r q V ∧ ∃ m, M.mem m ω ∧ M.mem i m ∧ RowHit_d M H j m r := by
  intro q hq qp j hj i hi
  obtain_dep ⟨U, g, gq⟩ := internal_generic_l O enum onto hq (fun h => KP.mem_irrefl_d kp D (h ▸ hq))
  obtain_dep ⟨m, hm, im, r, gr, a, code, ar⟩ := many U g (g.upward q p gq hp qp) j hj i hi
  obtain_dep ⟨s, gs, sq, sr⟩ := g.directed q r gq gr
  have sd := (g.proper s gs).1
  exact ⟨s, sd, sq, m, hm, im, a, code, (bits.down r s (g.proper r gr).1 sd sr a).1 ar⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
