import MillerPreference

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
set_predicate Ticket_d / ticket_m (J P t k i) in M :=
  ⟪∃ a b, kpair_sat_l(a, P, t) ∧ kpair_sat_l(b, a, k) ∧ entry_sat_l(b, i, J)⟫

variable {N H B C R J : M.Domain}

def Tickets (M : Structure.{u}) (ω N S J : M.Domain) : Prop :=
  (∀ P t k, M.mem P N → M.mem t S → M.mem k ω → ∃ i, M.mem i ω ∧ Ticket_d M J P t k i) ∧
  ∀ P t k Q u l i, Ticket_d M J P t k i → Ticket_d M J Q u l i → P = Q ∧ t = u ∧ k = l

theorem tickets (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (count : M.CardinalLessOrEqual pairs N ω) : ∃ J, Tickets M ω N S J := by
  have size : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have small := ZF.countable_fseq_l pairs zf hw size pos.1
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs N S
  obtain_dep ⟨X, triples⟩ := ZF.exists_cartesianProduct zf pairs W ω
  obtain_dep ⟨F, inj⟩ := ZF.countable_product_l pairs zf hw
    (ZF.countable_product_l pairs zf hw count small prod) size triples
  refine ⟨F, fun P t k hp ht hk => ?_, ?_⟩
  · obtain_dep ⟨a, pa⟩ := (pairs).total P t
    obtain_dep ⟨b, ab⟩ := (pairs).total a k
    obtain_dep ⟨i, hi, bi⟩ := inj.1.2.2 b ((triples b).mpr
      ⟨a, (prod a).mpr ⟨P, hp, t, ht, pa⟩, k, hk, ab⟩)
    exact ⟨i, hi, a, b, pa, ab, bi⟩
  rintro P t k Q u l i ⟨a, b, pa, ab, bi⟩ ⟨c, d, qc, cd, di⟩
  have eq := inj.2 b d i bi di
  subst d
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ab cd
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pa qc
  exact ⟨rfl, rfl, rfl⟩

theorem split_above (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) {v Q w P}
    (ws : M.mem w S) (narrow : Narrow_d M P w Q)
    (split : Split_d pairs ω Q v) : M.MemberSubset w v := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨a, ha, _, u, hu, su⟩ := split o ho
  obtain_dep ⟨b, _, ab, z, hz, sz⟩ := split a ha
  have eq := siblings Z pos ws su sz (child Z hw pos ws su no (narrow.2 u hu).symm)
    (child Z hw pos ws sz no (narrow.2 z hz).symm)
  exact KP.mem_irrefl_d kp b (eq ▸ ab)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Move_d / move_m (ω A N H B C P t k x l) in M using I :=
  ⟪∃ m ∈ ω, x ∈ m ∧ ∃ w ∈ P, fseq_end_sat_l(ω, w, t, m) ∧
    ∃ Q ∈ N, ∃ v, w ⊆ v ∧ Q ⊆ P ∧ preferred_sat_l(ω, A, N, H, B, C, Q, v, l) ∧
      block_sat_l(A, H, B, C, k, x, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReplyAt_d / replyAt_m (ω A N H B C R J x i l) in M using I :=
  ⟪∀ P ∈ N, ∀ t, ∀ k ∈ ω, ticket_sat_l(J, P, t, k, i) → P ⊆ R →
    preferred_sat_l(ω, A, N, H, B, C, P, t, k) → move_sat_l(ω, A, N, H, B, C, P, t, k, x, l)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Deadline_d / deadline_m (ω A N H B C R J x y) in M using I :=
  ⟪∀ i ∈ x, ∃ l ∈ y, replyAt_sat_l(ω, A, N, H, B, C, R, J, x, i, l)⟫

/-- A change of label may require a new threshold. Bound that threshold
simultaneously for all triples whose ticket precedes the current point. -/
theorem deadlines (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (sub : M.MemberSubset N A) (code : Tickets M ω N S J)
    (dense : ∀ P, M.mem P N → M.MemberSubset P R →
      ∃ Q, M.mem Q N ∧ M.MemberSubset Q P ∧ Favoured pairs ω A N H B C Q) :
    ∃ f, M.IsSetFunctionFromTo pairs f ω ω ∧
      ∀ x y, Entry_d M x y f → Deadline_d pairs ω A N H B C R J x y := by
  let η := ((((((((Definable.nilEnv J).push ω).push A).push N).push H).push B).push C).push R).push J
  let φ : BinarySchema 8 := {
    code := closedₛ deadline_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law x y : φ.denote η x y ↔ Deadline_d pairs ω A N H B C R J x y :=
    readₛ deadline_sat_l pairs Z.1 ((η.push x).push y) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := ω) (by
    intro x hx
    let ψ : BinarySchema 9 := {
      code := closedₛ replyAt_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have reply i l : ψ.denote (η.push x) i l ↔ ReplyAt_d pairs ω A N H B C R J x i l :=
      readₛ replyAt_sat_l pairs Z.1 (((η.push x).push i).push l)
        (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨g, gn, values⟩ := ZFC.uniformize_formula_l pairs Z ψ (η.push x) (X := ω) (Y := ω) (by
      intro i hi
      by_cases used : ∃ P t k, M.mem P N ∧ M.mem k ω ∧ Ticket_d M J P t k i ∧
          M.MemberSubset P R ∧ Preferred_d pairs ω A N H B C P t k
      case neg =>
        exact ⟨i, hi, (reply i i).mpr (fun P hp t k hk tk pr pref =>
          (used ⟨P, t, k, hp, hk, tk, pr, pref⟩).elim)⟩
      obtain_dep ⟨P, t, k, hp, hk, tk, pr, pref⟩ := used
      obtain_dep ⟨m, hm, xm, w, wp, ext, L, ln, narrow, block⟩ := pref.2.2 x hx
      obtain_dep ⟨Q, qn, ql, v, l, hl, good⟩ := dense L ln (go narrow.1 pr)
      have ws := ((pos.2.1 P).mp (sub P hp)).1.1 w wp
      have wv := split_above Z hw pos ws (narrow_down ql narrow) good.2.1
      refine ⟨l, hl, (reply i l).mpr (fun P' _ t' k' _ tk' _ _ => ?_)⟩
      obtain ⟨rfl, rfl, rfl⟩ := code.2 P t k P' t' k' i tk tk'
      exact ⟨m, hm, xm, w, wp, ext, Q, qn, v, wv, go ql narrow.1, good,
        fun a ha ka ax => colour_down ql (block a ha ka ax)⟩)
    obtain_dep ⟨y, hy, bound⟩ := ZF.omega_prefix_bound_l zf hw gn hx
    refine ⟨y, hy, (law x y).mpr (fun i ix => ?_)⟩
    obtain_dep ⟨l, _, il⟩ := gn.2.2 i ((hw.isOrdinal kp).transitive x hx i ix)
    exact ⟨l, bound i l (Or.inl ix) il, (reply i l).mp (values i l il)⟩)
  exact ⟨f, fn, fun x y xy => (law x y).mp (pick x y xy)⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
