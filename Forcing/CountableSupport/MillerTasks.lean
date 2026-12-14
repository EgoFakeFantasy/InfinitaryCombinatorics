import MillerProper
import CountableBounds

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
set_predicate Pass_d / pass_m (N E i Q) in M :=
  ⟪Q ∈ N → entry_sat_l(i, Q, E)⟫

variable (M : Structure.{u}) in
set_predicate RowTask_d / rowTask_m (A N E i D) in M :=
  ⟪∀ Q, Q ∈ D ↔ Q ∈ A ∧ pass_sat_l(N, E, i, Q)⟫

variable {E N p : M.Domain}

/-- All requirements are local to the selected set of labels. A task at
i can be met above each node, without making N closed under arbitrary
dense sets defined from the whole schedule. -/
def LocalTasks (M : Structure.{u}) (ω N E : M.Domain) : Prop :=
  ∀ i, M.mem i ω → ∀ P, M.mem P N → ∀ w, M.mem w P →
    ∃ Q, M.mem Q N ∧ M.mem w Q ∧ M.MemberSubset Q P ∧ Entry_d M i Q E

theorem task_schedule (pos : Poset_d pairs ω A T S) (sub : M.MemberSubset N A)
    (tasks : LocalTasks M ω N E) :
    ∃ J, (∀ i D, Task_d M A T J i D → RowTask_d M A N E i D) ∧
      (∀ i, M.mem i ω → ∃ D, Task_d M A T J i D) := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf A
  let η := (((Definable.nilEnv A).push A).push N).push E
  let φ : BinarySchema 3 := { code := closedₛ rowTask_m (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1) }
  have read i D : φ.denote η D i ↔ RowTask_d M A N E i D :=
    readₛ rowTask_sat_l M Z.1 ((η.push D).push i) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨J, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η ω P
  refine ⟨J, fun i D h => (read i D).mp (((edge D i).mp h.1).2.2), fun i hi => ?_⟩
  let ρ := (((Definable.nilEnv N).push N).push E).push i
  let ψ : UnarySchema 3 := { code := closedₛ pass_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d zf ψ ρ A
  have row : RowTask_d M A N E i D := fun Q => (hd Q).trans (and_congr Iff.rfl
    (readₛ pass_sat_l M Z.1 (ρ.push Q) (.bound 3) (.bound 2) (.bound 1) .newest))
  have da : M.MemberSubset D A := fun Q h => ((row Q).mp h).1
  have nz Q (h : M.mem Q A) : Q ≠ A := fun e => KP.mem_irrefl_d kp A (e ▸ h)
  refine ⟨D, (edge D i).mpr ⟨(power D).mpr da, hi, (read i D).mpr row⟩,
    fun Q h => ⟨da Q h, nz Q (da Q h)⟩, fun Q hq ne => ?_⟩
  by_cases hn : M.mem Q N
  · obtain_dep ⟨w, wp, _⟩ := ((pos.2.1 Q).mp hq).2.1
    obtain_dep ⟨R, hr, _, rq, hit⟩ := tasks i hi Q hn w wp
    have ra := sub R hr
    exact ⟨R, ⟨ra, nz R ra, (pos.2.2.2 R Q).mpr ⟨ra, hq, rq⟩⟩,
      (row R).mpr ⟨ra, fun _ => hit⟩⟩
  exact ⟨Q, ⟨hq, ne, (pos.2.2.2 Q Q).mpr ⟨hq, hq, fun _ h => h⟩⟩,
    (row Q).mpr ⟨hq, fun h => (hn h).elim⟩⟩

/-- One fusion makes all the task rows predense. The auxiliary dense
sets accept every condition outside N. All labels of the fusion belong
to N, so only genuine solutions survive. -/
theorem local_fusion (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (sub : M.MemberSubset N A) (tasks : LocalTasks M ω N E) (pn : M.mem p N) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧
      ∀ i, M.mem i ω → ∀ r, M.mem r A → M.MemberSubset r q →
        ∃ P, M.mem P N ∧ Entry_d M i P E ∧ Cmp_d M A T A r P := by
  obtain_dep ⟨J, rows, total⟩ := task_schedule Z pos sub tasks
  obtain_dep ⟨X, H, run⟩ := run_of_choices Z hw pos (J := J) (N := N) (p := p) (by
    intro i hi L front w branch
    obtain_dep ⟨t, P, a, tp, wp, ext⟩ := branch
    obtain_dep ⟨Q, qn, wq, qp, hit⟩ := tasks i hi P (front.1 t P tp).2.1 w wp
    have hq := sub Q qn
    obtain_dep ⟨v, hv, wv, split⟩ := ((pos.2.1 Q).mp hq).2.2 w wq
    obtain_dep ⟨y, pair⟩ := (pairs).total v Q
    exact ⟨y, v, Q, pair, hq, qn, hv, split, wv,
      fun D task => (rows i D task Q).mpr ⟨hq, fun _ => hit⟩, t, P, a, tp, wp, ext, qp⟩)
    (sub p pn) pn
  obtain_dep ⟨q, fusion, hq, qp⟩ := fuse Z hw pos run
  refine ⟨q, hq, qp, fun i hi r hr rq => ?_⟩
  obtain_dep ⟨D, task⟩ := total i hi
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨L, _, il⟩ := run.seq.2.2 i hi
  obtain_dep ⟨K, t, P, jk, tp, tr⟩ := meets Z hw pos run fusion hr rq j hj
  have pn' := ((run.valid j K jk).1 t P tp).2.1
  have pd := ((run.step i j L K ij il jk).2 t P tp).1 D task
  exact ⟨P, pn', ((rows i D task P).mp pd).2 pn', compatible Z hw pos run fusion hr rq jk tp tr⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
