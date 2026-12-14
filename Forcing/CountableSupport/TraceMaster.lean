import BasisUnion

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ γ F K D V b E X p : M.Domain}

variable (M : Structure.{u}) in
set_predicate AtCut_d / atCut_m (F E V i r d) in M :=
  ⟪entry_sat_l(i, d, E) ∧ (∃ B, entry_sat_l(i, B, F) ∧ d ∈ B) ∧ entry_sat_l(r, d, V)⟫

variable (M : Structure.{u}) in
set_predicate CutSet_d / cutSet_m (F E D V i p A) in M :=
  ⟪∀ r, r ∈ A ↔ r ∈ D ∧ (cmp_sat_l(D, V, D, r, p) → ∃ d, atCut_sat_l(F, E, V, i, r, d))⟫

/-- Refine the proper club twice. For each label i the model contains
the corresponding dense set, and every member of that dense set in the
model has a witnessing prefix condition in the model. -/
theorem trace_master (hw : M.IsOmega ω) (proper : Proper_d pairs ω D V D)
    (cnt : M.CardinalLessOrEqual pairs X ω) (ed : ∀ i d, Entry_d M i d E → M.mem d D)
    (hp : M.mem p D) (F : M.Domain) :
    ∃ N q, M.CardinalLessOrEqual pairs N ω ∧ Below_d M D V D q p ∧
      Mstr_d M D V D N q ∧ ∀ i, M.mem i X →
        (∃ A, M.mem A N ∧ CutSet_d M F E D V i p A) ∧
        (∀ r, M.mem r N → (∃ d, AtCut_d M F E V i r d) →
          ∃ d, M.mem d N ∧ AtCut_d M F E V i r d) := by
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf D
  obtain_dep ⟨W, un⟩ := KP.exists_unionOfTwo kp D P
  have dw : M.MemberSubset D W := fun d hd => (un d).mpr (Or.inl hd)
  obtain_dep ⟨C, hc, master⟩ := proper W dw
  let η := ((((Definable.nilEnv F).push F).push E).push D).push V
  let φ : UnarySchema (4+1+2) := {
    code := closedₛ cutSet_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest }
  have read i A : φ.denote (((η.push i).push p).push p) A ↔ CutSet_d M F E D V i p A :=
    readₛ cutSet_sat_l M Z.1 ((((η.push i).push p).push p).push A)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest
  let ψ : UnarySchema (4+1+2) := {
    code := closedₛ atCut_m (.bound 7) (.bound 6) (.bound 4) (.bound 3) (.bound 2) .newest }
  have pick i r d : ψ.denote (((η.push i).push r).push p) d ↔ AtCut_d M F E V i r d :=
    readₛ atCut_sat_l M Z.1 ((((η.push i).push r).push p).push d)
      (.bound 7) (.bound 6) (.bound 4) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨H, hh, sets⟩ := labelled_club pairs Z hw cnt hc φ η
  obtain_dep ⟨J, hj, hits⟩ := labelled_club pairs Z hw cnt hh ψ η
  obtain_dep ⟨a, empty, _⟩ := hw.1.1
  obtain_dep ⟨S, hs⟩ := KP.exists_insert kp a p
  obtain_dep ⟨N, hn, sn⟩ := hj.unbounded S (fun x hx =>
    ((hs x).mp hx).elim (fun h => (empty x h).elim) (fun e => e.symm ▸ dw p hp))
    (ZF.countable_insert_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
      (fun x h => (empty x h).elim)) hs)
  have pn := sn p ((hs p).mpr (Or.inr rfl))
  obtain ⟨nh, close⟩ := hits N hn
  obtain ⟨nc, capture⟩ := sets N nh
  obtain_dep ⟨q, qp, mq⟩ := master N nc p pn hp (fun e => KP.mem_irrefl_d kp D (e ▸ hp))
  refine ⟨N, q, (hj.members N hn).2, qp, mq, fun i hi => ⟨?_, ?_⟩⟩
  · let σ := (η.push i).push p
    let χ : UnarySchema 6 := {
      code := closedₛ .imp (cmp_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 1))
        (.existsE (atCut_m (.bound 7) (.bound 6) (.bound 4) (.bound 3) (.bound 1) .newest)) }
    have view r : χ.denote σ r ↔ (Cmp_d M D V D r p → ∃ d, AtCut_d M F E V i r d) := by
      simp only [schema_eval, χ, Formula.satisfies_imp_iff, cmp_sat_l M Z.1,
        Formula.satisfies_exists_iff, atCut_sat_l M Z.1]
      rfl
    obtain_dep ⟨A, ha⟩ := ZF.separation_exists_d zf χ σ D
    have hA : CutSet_d M F E D V i p A := fun r => (ha r).trans (and_congr Iff.rfl (view r))
    obtain_dep ⟨B, bn, hB⟩ := capture i p p hi pn pn
      ⟨A, (un A).mpr (Or.inr ((power A).mpr (fun r h => ((ha r).mp h).1))), (read i A).mpr hA⟩
    exact ⟨B, bn, (read i B).mp hB⟩
  · rintro r rn ⟨d, h⟩
    obtain_dep ⟨x, xn, hx⟩ := close i r p hi rn pn ⟨d, dw d (ed i d h.1), (pick i r d).mpr h⟩
    exact ⟨x, xn, (pick i r x).mp hx⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Tag_d / tag_m (X E F K p z) in M using I :=
  ⟪∃ i ∈ X, ∃ d ∈ E, kpair_sat_l(z, i, d) ∧ ∃ B R x, entry_sat_l(i, B, F) ∧
    entry_sat_l(i, R, K) ∧ d ∈ B ∧ Formula.satisfies_isRestriction_iff(x, p, i) ∧
    entry_sat_l(d, x, R)⟫

variable (M : Structure.{u}) in
set_predicate PredenseTrace_d / predenseTrace_m (D V X Y q) in M :=
  ⟪∀ i ∈ X, ∀ r, below_sat_l(D, V, D, r, q) → ∃ d, entry_sat_l(i, d, Y) ∧
    cmp_sat_l(D, V, D, r, d)⟫

/-- All tags refine the indicated restriction. The implication in CutSet
handles conditions already incompatible with p. -/
theorem cut_dense (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (hp : M.mem p D)
    (cover : CoversRows M γ F K E) {i H A} (hi : M.mem i γ) (ix : M.mem i X)
    (tags : ∀ z, M.mem z H ↔ Tag_d pairs X E F K p z)
    (set : CutSet_d M F H D V i p A) : Dense_set_d M D V D A := by
  have ne {r} (hr : M.mem r D) : r ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ hr)
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hi
  have link := sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)
  have O := (sys.stages γ D V hd hv).order
  have L := (sys.stages i B R hb hr).order
  refine ⟨fun r ra => ⟨((set r).mp ra).1, ne ((set r).mp ra).1⟩, ?_⟩
  intro r rd rn
  by_cases cmp : Cmp_d M D V D r p
  · obtain_dep ⟨u, ur, up⟩ := cmp
    obtain_dep ⟨a, ha, ua⟩ := link.restrict u ur.1
    obtain_dep ⟨x, hx, px⟩ := link.restrict p hp
    obtain_dep ⟨d, de, db, da⟩ := cover i B R hi hb hr a ha
    obtain_dep ⟨s, sd, su⟩ := splice_below Z link ur.1 ua db da
    obtain_dep ⟨z, zd⟩ := (pairs).total i d
    have dx := L.trans d a x db ha hx da (link.mono u p a x ur.1 hp ua px up)
    have tag : Entry_d M i d H :=
      ⟨z, zd, (tags z).mpr ⟨i, ix, d, de, zd, B, R, x, hb, hr, db, px, dx⟩⟩
    exact ⟨s, ⟨sd.1, sd.2.1, O.trans s u r sd.1 ur.1 rd su ur.2.2⟩,
      (set s).mpr ⟨sd.1, fun _ => ⟨d, tag, ⟨B, hb, db⟩, sd.2.2⟩⟩⟩
  exact ⟨r, below_refl_l O rd rn, (set r).mpr ⟨rd, fun h => (cmp h).elim⟩⟩

/-- One master condition suffices for all labels. Intersect the positive
tags with X × N, a countable ground set even for nonstandard omega. -/
theorem make_trace (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (proper : Proper_d pairs ω D V D)
    (hp : M.mem p D) (sub : M.MemberSubset X γ) (cnt : M.CardinalLessOrEqual pairs X ω)
    (ed : M.MemberSubset E D) (cover : CoversRows M γ F K E)
    {W} (prod : M.IsCartesianProduct pairs W X E) :
    ∃ Y q, M.MemberSubset Y W ∧ M.CardinalLessOrEqual pairs Y ω ∧
      (∀ z, M.mem z Y → Tag_d pairs X E F K p z) ∧ M.mem q D ∧ PredenseTrace_d M D V X Y q := by
  let η := (((((Definable.nilEnv X).push X).push E).push F).push K).push p
  let φ : UnarySchema 5 := {
    code := closedₛ tag_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read z : φ.denote η z ↔ Tag_d pairs X E F K p z :=
    readₛ tag_sat_l pairs Z.1 (η.push z) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H, hh⟩ := ZF.separation_exists_d zf φ η W
  have tags z : M.mem z H ↔ Tag_d pairs X E F K p z := by
    refine ⟨fun h => (read z).mp ((hh z).mp h).2, fun h => (hh z).mpr ⟨?_, (read z).mpr h⟩⟩
    obtain_dep ⟨i, ix, d, de, pair, _⟩ := h
    exact (prod z).mpr ⟨i, ix, d, de, pair⟩
  have mem : ∀ i d, Entry_d M i d H → M.mem d D := by
    rintro i d ⟨z, pair, hz⟩
    obtain_dep ⟨j, _, a, ae, pair', _⟩ := (tags z).mp hz
    exact (kpair_injective_l M pair' pair).2 ▸ ed a ae
  obtain_dep ⟨N, q, small, qp, mq, close⟩ := trace_master Z hw proper cnt mem hp F
  obtain_dep ⟨U, pu⟩ := ZF.exists_cartesianProduct zf pairs X N
  obtain_dep ⟨Y, inter⟩ := KP.intersection_exists_d kp H U
  obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset Y U from fun z hz => ((inter z).mp hz).2)
  obtain_dep ⟨k, hk⟩ := ZF.countable_product_l pairs zf hw cnt small pu
  refine ⟨Y, q, fun z hz => ((hh z).mp ((inter z).mp hz).1).1,
    ZF.exists_compositionInjection zf pairs hj hk,
    fun z hz => (tags z).mp ((inter z).mp hz).1, qp.1, ?_⟩
  intro i ix r rq
  obtain ⟨ex, pick⟩ := close i ix
  obtain_dep ⟨A, an, set⟩ := ex
  have da := cut_dense Z sys hd hv hp cover (sub i ix) ix tags set
  obtain_dep ⟨s, sa, sn, u, ur, us⟩ := mq.2.2 A an da r rq
  have O := (sys.stages γ D V hd hv).order
  obtain ⟨sd, find⟩ := (set s).mp sa
  have up := O.trans u q p ur.1 qp.1 hp (O.trans u r q ur.1 rq.1 qp.1 ur.2.2 rq.2.2) qp.2.2
  obtain_dep ⟨d, dn, tag, _, sd'⟩ := pick s sn (find ⟨u, ⟨ur.1, ur.2.1, us⟩, up⟩)
  have dd := mem i d tag
  obtain_dep ⟨z, pair, zh⟩ := tag
  exact ⟨d, ⟨z, pair, (inter z).mpr ⟨zh, (pu z).mpr ⟨i, ix, d, dn, pair⟩⟩⟩,
    u, ur, O.trans u s d ur.1 sd dd us sd'⟩

end InfinitaryCombinatorics.CountableSupport
