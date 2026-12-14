import MillerOptions
import MillerThinFusion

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
set_predicate Off_d / off_m (A H i P) in M :=
  ⟪∀ Q ∈ A, Q ⊆ P → ¬ mark_sat_l(A, H, i, Q)⟫

variable (M : Structure.{u}) in
set_predicate Bit_d / bit_m (A H i P Q) in M :=
  ⟪Q ⊆ P ∧ (mark_sat_l(A, H, i, Q) ∨ off_sat_l(A, H, i, Q))⟫

variable (M : Structure.{u}) in
set_predicate ConeClosed_d / coneClosed_m (N V) in M :=
  ⟪∀ P ∈ V, ∀ Q ∈ N, Q ⊆ P → Q ∈ V⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Fan_d / fan_m (ω P t V) in M using I :=
  ⟪∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧ ∃ w ∈ P, fseq_end_sat_l(ω, w, t, m) ∧
    ∃ Q ∈ V, narrow_sat_l(P, w, Q)⟫

variable (M : Structure.{u}) in
set_predicate Solid_d / solid_m (A H i V) in M :=
  ⟪(∀ Q ∈ V, mark_sat_l(A, H, i, Q)) ∨ (∀ Q ∈ V, off_sat_l(A, H, i, Q))⟫

variable (M : Structure.{u}) in
set_predicate SolidStep_d / solidStep_m (A H i V U) in M :=
  ⟪U ⊆ V ∧ solid_sat_l(A, H, i, U)⟫

variable {N H p V t : M.Domain}

structure Deciding (M : Structure.{u}) (ω A H N : M.Domain) : Prop where
  sub : M.MemberSubset N A
  cones : ∀ P, M.mem P N → ∀ w, M.mem w P → ∃ Q, M.mem Q N ∧ Narrow_d M P w Q
  bits : ∀ P, M.mem P N → ∀ i, M.mem i ω → ∃ Q, M.mem Q N ∧ Bit_d M A H i P Q

theorem deciding (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) (hp : M.mem p A)
    (H : M.Domain) : ∃ N, M.mem p N ∧ M.CardinalLessOrEqual pairs N ω ∧ Deciding M ω A H N := by
  let ρ := ((Definable.nilEnv H).push A).push H
  let ψ : UnarySchema (2+1+2) := {
    code := closedₛ bit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest }
  have law i P Q : ψ.denote (((ρ.push i).push P).push p) Q ↔ Bit_d M A H i P Q :=
    readₛ bit_sat_l M Z.1 ((((ρ.push i).push P).push p).push Q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨N, pn, sub, size, cones, bits⟩ := options_for Z hw pos hp ψ ρ (by
    intro P pa _ i _
    by_cases off : Off_d M A H i P
    · exact ⟨P, pa, fun _ h => h, (law i P P).mpr ⟨fun _ h => h, Or.inr off⟩⟩
    obtain_dep ⟨Q, h⟩ := Classical.not_forall.mp off
    obtain_dep ⟨qa, h⟩ := Classical.not_imp.mp h
    obtain_dep ⟨qp, hit⟩ := Classical.not_imp.mp h
    exact ⟨Q, qa, qp, (law i P Q).mpr ⟨qp, Or.inl (Classical.not_not.mp hit)⟩⟩)
  refine ⟨N, pn, size, sub, cones, fun P hP i hi => ?_⟩
  obtain_dep ⟨Q, qn, ok⟩ := bits P hP i hi
  exact ⟨Q, qn, (law i P Q).mp ok⟩

theorem mark_down {P Q i} (qp : M.MemberSubset Q P) (mark : Mark_d M A H i P) :
    Mark_d M A H i Q := by
  obtain_dep ⟨R, hr, pr, ir⟩ := mark
  exact ⟨R, hr, go qp pr, ir⟩

theorem off_down {P Q i} (qp : M.MemberSubset Q P) (off : Off_d M A H i P) :
    Off_d M A H i Q := fun R hr rq => off R hr (go rq qp)

theorem narrow_down {P w Q R} (rq : M.MemberSubset R Q) (n : Narrow_d M P w Q) :
    Narrow_d M P w R := ⟨go rq n.1, fun a ha => n.2 a (rq a ha)⟩

/-- Partition a fan by the next bit, allowing further decisions below
each child. At least one colour is still available arbitrarily far out. -/
theorem fan_step (hw : M.IsOmega ω) (dec : Deciding M ω A H N)
    (vn : M.MemberSubset V N) (closed : ConeClosed_d M N V) (fan : Fan_d pairs ω p t V)
    {i} (hi : M.mem i ω) :
    ∃ U, M.MemberSubset U N ∧ ConeClosed_d M N U ∧ Fan_d pairs ω p t U ∧ SolidStep_d M A H i V U := by
  let η := (((Definable.nilEnv A).push A).push H).push i
  let φ : UnarySchema 3 := { code := closedₛ mark_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ψ : UnarySchema 3 := { code := closedₛ off_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Y, sy⟩ := ZF.separation_exists_d zf φ η V
  obtain_dep ⟨D, sd⟩ := ZF.separation_exists_d zf ψ η V
  have yes Q : M.mem Q Y ↔ M.mem Q V ∧ Mark_d M A H i Q :=
    (sy Q).trans (and_congr Iff.rfl (readₛ mark_sat_l M Z.1 (η.push Q)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have no Q : M.mem Q D ↔ M.mem Q V ∧ Off_d M A H i Q :=
    (sd Q).trans (and_congr Iff.rfl (readₛ off_sat_l M Z.1 (η.push Q)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have yv : M.MemberSubset Y V := fun Q h => ((yes Q).mp h).1
  have dv : M.MemberSubset D V := fun Q h => ((no Q).mp h).1
  by_cases hy : Fan_d pairs ω p t Y
  · exact ⟨Y, go yv vn, fun P hp Q hq qp => (yes Q).mpr
      ⟨closed P (yv P hp) Q hq qp, mark_down qp ((yes P).mp hp).2⟩,
      hy, yv, Or.inl (fun Q h => ((yes Q).mp h).2)⟩
  refine ⟨D, go dv vn, fun P hp Q hq qp => (no Q).mpr
    ⟨closed P (dv P hp) Q hq qp, off_down qp ((no P).mp hp).2⟩,
    ?_, dv, Or.inr (fun Q h => ((no Q).mp h).2)⟩
  obtain_dep ⟨a, h⟩ := Classical.not_forall.mp hy
  obtain_dep ⟨ha, bound⟩ := Classical.not_imp.mp h
  intro b hb
  have ord := hw.isOrdinal kp
  have both : ∃ m, M.mem m ω ∧ M.mem a m ∧ M.mem b m ∧
      ∃ w, M.mem w p ∧ Fseq_end_d pairs ω w t m ∧ ∃ Q, M.mem Q V ∧ Narrow_d M p w Q := by
    rcases ord.wellOrder.linear.compare a ha b hb with eq | ab | ba
    · have same := Z.1.eq_of_same_members a b eq
      subst a
      obtain_dep ⟨m, hm, bm, hit⟩ := fan b hb
      exact ⟨m, hm, bm, bm, hit⟩
    · obtain_dep ⟨m, hm, bm, hit⟩ := fan b hb
      exact ⟨m, hm, (ord.mem hm).transitive b bm a ab, bm, hit⟩
    obtain_dep ⟨m, hm, am, hit⟩ := fan a ha
    exact ⟨m, hm, am, (ord.mem hm).transitive a am b ba, hit⟩
  obtain_dep ⟨m, hm, am, bm, w, wp, ext, Q, qv, narrow⟩ := both
  obtain_dep ⟨R, rn, rq, colour⟩ := dec.bits Q (vn Q qv) i hi
  have rv := closed Q qv R rn rq
  rcases colour with hit | off
  · exact (bound ⟨m, hm, am, w, wp, ext, R, (yes R).mpr ⟨rv, hit⟩, narrow_down rq narrow⟩).elim
  exact ⟨m, hm, bm, w, wp, ext, R, (no R).mpr ⟨rv, off⟩, narrow_down rq narrow⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
