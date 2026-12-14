import MillerCone
import YesMetaZFC.SetTheory.IndexedChoice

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

/- Each front is a relation from incomparable splitting nodes to
conditions in N. Labels are conditions, not merely subtrees of a
condition in the dense set. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Front_d / front_m (ω A N L) in M using I :=
  ⟪(∀ t P, entry_sat_l(t, P, L) → P ∈ A ∧ P ∈ N ∧ t ∈ P ∧ split_sat_l(ω, P, t)) ∧
    (∀ t P u Q, entry_sat_l(t, P, L) → entry_sat_l(u, Q, L) → t ⊆ u →
      Formula.satisfies_extensionalEq_iff_eq(t, u) ∧ Formula.satisfies_extensionalEq_iff_eq(P, Q))⟫

variable (M : Structure.{u}) in
set_predicate Task_d / task_m (A T J i D) in M :=
  ⟪entry_sat_l(D, i, J) ∧ dense_set_sat_l(A, T, A, D)⟫

variable (M : Structure.{u}) in
set_predicate Accept_d / accept_m (A w P D Q) in M :=
  ⟪Q ∈ A ∧ Q ∈ D ∧ narrow_sat_l(P, w, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BranchAt_d / branchAt_m (ω L w) in M using I :=
  ⟪∃ t P a, entry_sat_l(t, P, L) ∧ w ∈ P ∧ fseq_end_sat_l(ω, w, t, a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Choose_d / choose_m (ω A T N J i L w y) in M using I :=
  ⟪∃ v Q, kpair_sat_l(y, v, Q) ∧ Q ∈ A ∧ Q ∈ N ∧ v ∈ Q ∧ split_sat_l(ω, Q, v) ∧
    w ⊆ v ∧ (∀ D, task_sat_l(A, T, J, i, D) → Q ∈ D) ∧
    (∃ t P a, entry_sat_l(t, P, L) ∧ w ∈ P ∧ fseq_end_sat_l(ω, w, t, a) ∧ Q ⊆ P)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Advance_d / advance_m (ω A T J i L K) in M using I :=
  ⟪(∀ t P, entry_sat_l(t, P, L) → (∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧
    (∃ u v Q, fseq_end_sat_l(ω, u, t, m) ∧ u ⊆ v ∧ entry_sat_l(v, Q, K)))) ∧
    (∀ v Q, entry_sat_l(v, Q, K) →
      (∀ D, task_sat_l(A, T, J, i, D) → Q ∈ D) ∧
      (∃ t P a w, entry_sat_l(t, P, L) ∧ fseq_end_sat_l(ω, w, t, a) ∧
        w ⊆ v ∧ Q ⊆ P ∧
        (∀ z R, entry_sat_l(z, R, K) → w ⊆ z → Formula.satisfies_extensionalEq_iff_eq(v, z))))⟫

variable {N J L K : M.Domain}

def Closed (A S N : M.Domain) : Prop :=
  ∀ w P D, M.mem w S → M.mem P N → M.mem D N → (∃ Q, Accept_d M A w P D Q) →
    ∃ Q, M.mem Q N ∧ Accept_d M A w P D Q

theorem club (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {X} (inc : M.MemberSubset A X) :
    ∃ C, Cc_club_d pairs ω X C ∧ ∀ N, M.mem N C → Closed (M := M) A S N := by
  let ρ := (Definable.nilEnv A).push A
  let φ : UnarySchema (1+1+2) := {
    code := closedₛ accept_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read w P D Q : φ.denote (((ρ.push w).push P).push D) Q ↔ Accept_d M A w P D Q :=
    readₛ accept_sat_l M ((((ρ.push w).push P).push D).push Q)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have small := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) pos.1
  obtain_dep ⟨C, hc, _⟩ := ZFC.cc_all_l pairs Z hw X
  obtain_dep ⟨V, hv, reply⟩ := labelled_club pairs Z hw small hc φ ρ
  refine ⟨V, hv, ?_⟩
  rintro N hn w P D hs hp hd ⟨Q, hq⟩
  obtain_dep ⟨y, hy, h⟩ := (reply N hn).2 w P D hs hp hd
    ⟨Q, inc Q hq.1, (read w P D Q).mpr hq⟩
  exact ⟨y, hy, (read w P D y).mp h⟩

theorem branch_choice (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (closed : Closed (M := M) A S N) (inj : M.IsSetInjectionFromTo pairs J N ω)
    (front : Front_d pairs ω A N L) (i : M.Domain)
    {w} (branch : BranchAt_d pairs ω L w) :
    ∃ y, Choose_d pairs ω A T N J i L w y := by
  classical
  obtain_dep ⟨t, P, a, entry, wp, ext⟩ := branch
  obtain ⟨hp, pn, _, _⟩ := front.1 t P entry
  have ws := ((pos.2.1 P).mp hp).1.1 w wp
  have next : ∃ Q, M.mem Q A ∧ M.mem Q N ∧ M.mem w Q ∧ M.MemberSubset Q P ∧
      ∀ D, Task_d M A T J i D → M.mem Q D := by
    by_cases task : ∃ D, Task_d M A T J i D
    · obtain_dep ⟨D, di, dense⟩ := task
      obtain_dep ⟨R, hr, narrow⟩ := cone Z hw pos hp wp
      obtain_dep ⟨Q, qr, qd⟩ := dense.2 R hr (fun e => KP.mem_irrefl_d kp A (e ▸ hr))
      have sub := ((pos.2.2.2 Q R).mp qr.2.2).2.2
      obtain_dep ⟨U, un, hu, ud, up, guide⟩ := closed w P D ws pn (inj.1.input_mem_of_pairMember di)
        ⟨Q, qr.1, qd, go sub narrow.1, fun x hx => narrow.2 x (sub x hx)⟩
      obtain_dep ⟨o, ho, _⟩ := ((pos.2.1 U).mp hu).2.1
      refine ⟨U, hu, un, reaches Z hw pos hu ho ws (fun z hz _ => guide z hz), up, ?_⟩
      intro E ei
      exact inj.2 D E i di ei.1 ▸ ud
    · exact ⟨P, hp, pn, wp, fun _ h => h, fun D h => (task ⟨D, h⟩).elim⟩
  obtain_dep ⟨Q, hq, qn, wq, qp, hit⟩ := next
  obtain_dep ⟨v, hv, wv, split⟩ := ((pos.2.1 Q).mp hq).2.2 w wq
  obtain_dep ⟨y, pair⟩ := (pairs).total v Q
  exact ⟨y, v, Q, pair, hq, qn, hv, split, wv, hit, t, P, a, entry, wp, ext, qp⟩

/-- Immediate successors of distinct front nodes are incompatible. -/
theorem branch_unique (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (front : Front_d pairs ω A N L) {w w' v}
    (left : BranchAt_d pairs ω L w) (right : BranchAt_d pairs ω L w')
    (hv : M.mem v S) (wv : M.MemberSubset w v) (wv' : M.MemberSubset w' v) : w = w' := by
  obtain_dep ⟨s, P, a, sp, _, ext⟩ := left
  obtain_dep ⟨t, Q, b, tq, _, ext'⟩ := right
  have mem u R (e : Entry_d M u R L) : M.mem u S :=
    ((pos.2.1 R).mp (front.1 u R e).1).1.1 u (front.1 u R e).2.2.1
  have comp := compare Z hw pos (mem s P sp) (mem t Q tq) hv
    (go (Fseq_end_d.subset_l pairs ext) wv) (go (Fseq_end_d.subset_l pairs ext') wv')
  have st := comp.elim (fun h => (front.2 s P t Q sp tq h).1)
    (fun h => (front.2 t Q s P tq sp h).1.symm)
  subst t
  have eq := siblings Z pos hv ext ext' wv wv'
  subst b
  exact fseq_end_rebuild_l pairs Z.1 ext ext'

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Viable_d / viable_m (ω A T N J i L W w) in M using I :=
  ⟪∃ y ∈ W, choose_sat_l(ω, A, T, N, J, i, L, w, y)⟫

/-- Keep only immediate successors admitting a permitted new label.
Unboundedly many at each node suffice for the same fusion theorem. -/
theorem advance_thin (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (front : Front_d pairs ω A N L) (i : M.Domain) {W}
    (many : ∀ t P, Entry_d M t P L → ∀ n, M.mem n ω → ∃ m, M.mem m ω ∧ M.mem n m ∧
      ∃ w, M.mem w P ∧ Fseq_end_d pairs ω w t m ∧ Viable_d pairs ω A T N J i L W w) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω A N K ∧ Advance_d pairs ω A T J i L K := by
  let ρ := (((((((Definable.nilEnv ω).push ω).push A).push T).push N).push J).push i).push L
  let φ : BinarySchema 7 := {
    code := closedₛ choose_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read w y : φ.denote ρ w y ↔ Choose_d pairs ω A T N J i L w y :=
    readₛ choose_sat_l pairs Z.1 ((ρ.push w).push y) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let η := ρ.push W
  let ψ : UnarySchema 8 := {
    code := closedₛ viable_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨B, spec⟩ := ZF.separation_exists_d zf ψ η S
  have br w : M.mem w B ↔ M.mem w S ∧ Viable_d pairs ω A T N J i L W w :=
    (spec w).trans (and_congr Iff.rfl (readₛ viable_sat_l pairs Z.1 (η.push w)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))
  have branch w (hb : M.mem w B) : BranchAt_d pairs ω L w := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, t, P, a, tp, wp, ext, _⟩ := ((br w).mp hb).2
    exact ⟨t, P, a, tp, wp, ext⟩
  obtain_dep ⟨H, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := B) (Y := W) (by
    intro w hw'
    obtain_dep ⟨y, hy, ok⟩ := ((br w).mp hw').2
    exact ⟨y, hy, (read w y).mpr ok⟩)
  obtain_dep ⟨K, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset K W := fun y hy =>
    ((range y).mp hy).elim fun _ h => fn.output_mem_of_pairMember h
  have info v Q (e : Entry_d M v Q K) :
      ∃ w y, M.mem w B ∧ Entry_d M w y H ∧ KPair_d M y v Q ∧ M.mem Q A ∧ M.mem Q N ∧
        M.mem v Q ∧ Split_d pairs ω Q v ∧ M.MemberSubset w v ∧
        (∀ D, Task_d M A T J i D → M.mem Q D) ∧
        ∃ t P a, Entry_d M t P L ∧ M.mem w P ∧ Fseq_end_d pairs ω w t a ∧ M.MemberSubset Q P := by
    obtain_dep ⟨y, pair, hy⟩ := e
    obtain_dep ⟨w, wy⟩ := (range y).mp hy
    obtain_dep ⟨v', Q', pair', rest⟩ := (read w y).mp (pick w y wy)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨w, y, fn.input_mem_of_pairMember wy, wy, pair, rest⟩
  have unique w y v Q z R (hb : M.mem w B) (wy : Entry_d M w y H)
      (pair : KPair_d M y v Q) (zr : Entry_d M z R K) (wz : M.MemberSubset w z) :
      v = z ∧ Q = R := by
    obtain_dep ⟨u, x, hu, ux, code, hr, _, hz, _, uz, _⟩ := info z R zr
    have same := branch_unique Z hw pos front (branch w hb) (branch u hu)
      (((pos.2.1 R).mp hr).1.1 z hz) wz uz
    subst u
    have eq := fn.1.2 w y x wy ux
    subst x
    exact kpair_injective_l M pair code
  refine ⟨K, sub, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v Q e
    obtain_dep ⟨_, _, _, _, _, hq, qn, hv, split, _⟩ := info v Q e
    exact ⟨hq, qn, hv, split⟩
  · intro v Q z R e zr vz
    obtain_dep ⟨w, y, hb, wy, pair, _, _, _, _, wv, _⟩ := info v Q e
    exact unique w y v Q z R hb wy pair zr (go wv vz)
  · intro t P e n hn
    have hp := (front.1 t P e).1
    obtain_dep ⟨m, hm, nm, w, wp, ext, x, xw, ok⟩ := many t P e n hn
    have hb := (br w).mpr ⟨((pos.2.1 P).mp hp).1.1 w wp, x, xw, ok⟩
    obtain_dep ⟨y, _, wy⟩ := fn.2.2 w hb
    obtain_dep ⟨v, Q, pair, _, _, _, _, wv, _⟩ := (read w y).mp (pick w y wy)
    exact ⟨m, hm, nm, w, v, Q, ext, wv, y, pair, (range y).mpr ⟨w, wy⟩⟩
  · intro v Q e
    obtain_dep ⟨w, y, hb, wy, pair, _, _, _, _, wv, hit, t, P, a, entry, _, ext, qp⟩ := info v Q e
    exact ⟨hit, t, P, a, w, entry, ext, wv, qp, fun z R zr wz =>
      (unique w y v Q z R hb wy pair zr wz).1⟩

/-- Uniformize once on the whole set of immediate successors. Each
such successor has just one selected descendant on the next front. -/
theorem advance_of_choices (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (front : Front_d pairs ω A N L) (i : M.Domain)
    (pickLabel : ∀ w, BranchAt_d pairs ω L w → ∃ y, Choose_d pairs ω A T N J i L w y)
    {W} (prod : M.IsCartesianProduct pairs W S A) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω A N K ∧ Advance_d pairs ω A T J i L K := by
  apply advance_thin Z hw pos front i
  intro t P e n hn
  obtain_dep ⟨m, hm, nm, w, wp, ext⟩ := (front.1 t P e).2.2.2 n hn
  obtain_dep ⟨y, hy⟩ := pickLabel w ⟨t, P, m, e, wp, ext⟩
  obtain_dep ⟨v, Q, pair, hq, _, hv, _⟩ := id hy
  exact ⟨m, hm, nm, w, wp, ext, y,
    (prod y).mpr ⟨v, ((pos.2.1 Q).mp hq).1.1 v hv, Q, hq, pair⟩, hy⟩

theorem advance (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (closed : Closed (M := M) A S N) (inj : M.IsSetInjectionFromTo pairs J N ω)
    (front : Front_d pairs ω A N L) (i : M.Domain)
    {W} (prod : M.IsCartesianProduct pairs W S A) :
    ∃ K, M.MemberSubset K W ∧ Front_d pairs ω A N K ∧ Advance_d pairs ω A T J i L K := by
  exact advance_of_choices Z hw pos front i
    (fun _ branch => branch_choice Z hw pos closed inj front i branch) prod

end Miller

end InfinitaryCombinatorics.CountableSupport
