import TraceGuide

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal Miller

variable {ω χ I N A T S P H : M.Domain}

variable (M : Structure.{u}) in
set_predicate Guide_d / guide_m (A T ω H P q) in M :=
  ⟪entry_sat_l(q, P, T) ∧ ∀ i ∈ ω, ∀ Y, entry_sat_l(i, Y, H) →
    ∀ r, below_sat_l(A, T, A, r, q) → ∃ v ∈ Y, cmp_sat_l(A, T, A, r, v)⟫

variable (M : Structure.{u}) in
set_predicate Solves_d / solves_m (H i Q) in M :=
  ⟪∀ Y, entry_sat_l(i, Y, H) → Q ∈ Y⟫

/-- Fuse all projected trace requests in the first extension. Narrowing
before meeting a request keeps the nominated node on the tree. -/
theorem trace_guide (hull : Hsub_d pairs ω χ I N) (wn : M.mem ω N)
    (an : M.mem A N) (pos : Poset_d pairs ω A T S)
    (hp : M.mem P A) (pn : M.mem P N)
    (dense : ∀ i, M.mem i ω → ∀ Q, M.mem Q A → M.mem Q N →
      ∃ R, M.mem R A ∧ M.mem R N ∧ Entry_d M R Q T ∧ Solves_d M H i R) :
    ∃ q, M.mem q A ∧ Guide_d M A T ω H P q := by
  obtain_dep ⟨L, cut⟩ := KP.intersection_exists_d kp A N
  let η := (Definable.nilEnv A).push H
  let φ : BinarySchema 1 := { code := closedₛ solves_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨E, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η L ω
  have law i Q : φ.denote η i Q ↔ Solves_d M H i Q :=
    readₛ solves_sat_l M Z.1 ((η.push i).push Q) (.bound 2) (.bound 1) .newest
  have tasks : LocalTasks M ω L E := by
    intro i hi Q ql w wq
    obtain ⟨hq, qn⟩ := (cut Q).mp ql
    obtain_dep ⟨D, dn, hd, narrow⟩ := trace_cone Z hull wn an pos hq qn wq
    obtain_dep ⟨R, hr, rn, rd, hit⟩ := dense i hi D hd dn
    have sub := ((pos.2.2.2 R D).mp rd).2.2
    have rl := (cut R).mpr ⟨hr, rn⟩
    obtain_dep ⟨o, ho, _⟩ := ((pos.2.1 R).mp hr).2.1
    have ws := ((pos.2.1 Q).mp hq).1.1 w wq
    exact ⟨R, rl, reaches Z hull.1 pos hr ho ws (fun z hz _ => narrow.2 z (sub z hz)),
      go sub narrow.1, (edge i R).mpr ⟨hi, rl, (law i R).mpr hit⟩⟩
  obtain_dep ⟨q, hq, qp, pred⟩ := local_fusion Z hull.1 pos
    (fun x h => ((cut x).mp h).1) tasks ((cut P).mpr ⟨hp, pn⟩)
  refine ⟨q, hq, (pos.2.2.2 q P).mpr ⟨hq, hp, qp⟩, ?_⟩
  intro i hi Y iy r rq
  obtain_dep ⟨v, _, iv, cmp⟩ := pred i hi r rq.1 (((pos.2.2.2 r q).mp rq.2.2).2.2)
  exact ⟨v, (law i v).mp (((edge i v).mp iv).2.2) Y iy, cmp⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
