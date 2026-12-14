import MillerSpacing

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
set_predicate Settled_d / settled_m (A H C X k P) in M :=
  ⟪∀ x ∈ X, ¬ k ∈ x → colour_sat_l(A, H, C, x, P)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ready_d / ready_m (ω A N H B C R X t P) in M using I :=
  ⟪P ⊆ R ∧ ∃ k ∈ ω, preferred_sat_l(ω, A, N, H, B, C, P, t, k) ∧
    settled_sat_l(A, H, C, X, k, P)⟫

variable (M : Structure.{u}) in
set_predicate Homogeneous_d / homogeneous_m (ω A H C X q) in M :=
  ⟪infiniteReal_sat_l(ω, X) ∧
    ∀ i ∈ X, ∀ r ∈ A, r ⊆ q → ∃ L ∈ A, L ⊆ r ∧ colour_sat_l(A, H, C, i, L)⟫

variable {N H B C R p : M.Domain}

/-- Keep agreement up to the threshold of every new label. If x is
the last point handled now, the next threshold lies below the next
point of X, so the unhandled tail contains no gap in the decisions. -/
theorem homogeneous_in {D} (pool : Reservoir pairs ω D) (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (hp : M.mem p A) (H : M.Domain) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ ∃ C X, M.mem X D ∧ (C = ω ∨ ∀ x, ¬ M.mem x C) ∧
      Homogeneous_d M ω A H C X q := by
  obtain_dep ⟨N, pn, count, dec⟩ := deciding Z hw pos hp H
  obtain_dep ⟨B, C, R, big, mono, rn, rp, dense⟩ := preference_in Z pool hw pos dec pn count
  obtain_dep ⟨J, code⟩ := tickets Z hw pos count
  obtain_dep ⟨f, fn, law⟩ := deadlines Z hw pos dec.sub code dense
  obtain_dep ⟨P₀, hn, pr, t₀, k₀, hk, pref⟩ := dense R rn (fun _ h => h)
  obtain_dep ⟨X, xd, xb, start, gaps⟩ := pool.gaps B big k₀ hk f fn
  have inf := pool.big X xd
  let η := ((((((((Definable.nilEnv J).push ω).push A).push N).push H).push B).push C).push R).push X
  let φ : BinarySchema 8 := {
    code := closedₛ ready_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have label t P : φ.denote η t P ↔ Ready_d pairs ω A N H B C R X t P :=
    readₛ ready_sat_l pairs Z.1 ((η.push t).push P) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η N S
  have root : Entry_d M t₀ P₀ W := (edge t₀ P₀).mpr
    ⟨((pos.2.1 P₀).mp (dec.sub P₀ hn)).1.1 t₀ pref.1, hn, (label t₀ P₀).mpr
      ⟨pr, k₀, hk, pref, fun x hx bad => (bad (start x hx)).elim⟩⟩
  let ρ := ((((Definable.nilEnv H).push A).push H).push C).push X
  let ψ : BinarySchema 4 := {
    code := closedₛ settled_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have settled i Q : ψ.denote ρ i Q ↔ Settled_d M A H C X i Q :=
    readₛ settled_sat_l M Z.1 ((ρ.push i).push Q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, _, task⟩ := name_rows_l M kp (ZF.separates_l zf) ψ ρ A ω
  have ord := hw.isOrdinal kp
  obtain_dep ⟨q, hq, qp, hit⟩ := thin_fusion Z hw pos (E := E) root (by
    intro t P tp
    obtain_dep ⟨_, hP, ok⟩ := (edge t P).mp tp
    obtain_dep ⟨_, _, _, good, _⟩ := (label t P).mp ok
    exact ⟨dec.sub P hP, good.1, good.2.1⟩) (by
    intro t P tp i hi n hn
    obtain_dep ⟨ht, hP, ok⟩ := (edge t P).mp tp
    obtain_dep ⟨pr, k, hk, good, old⟩ := (label t P).mp ok
    obtain_dep ⟨s, hs, ticket⟩ := code.1 P t k hP ht hk
    obtain_dep ⟨a, ha, ia, na⟩ := above_two Z hw hi hn
    obtain_dep ⟨b, hb, ab, sb⟩ := above_two Z hw ha hs
    obtain_dep ⟨x, hwx, bx, gap⟩ := gaps b hb
    have tr := (ord.mem hwx).transitive b bx
    have ix := tr i ((ord.mem hb).transitive a ab i ia)
    have nx := tr n ((ord.mem hb).transitive a ab n na)
    obtain_dep ⟨y, hy, xy⟩ := fn.2.2 x hwx
    obtain_dep ⟨l, ly, reply⟩ := law x y xy s (tr s sb)
    obtain_dep ⟨m, hm, xm, w, wp, ext, Q, qn, v, wv, qp, next, block⟩ :=
      reply P hP t k hk ticket pr good
    have done z (hz : M.mem z X) (xz : ¬ M.mem x z) : Colour_d M A H C z Q := by
      by_cases kz : M.mem k z
      · exact block z (xb z hz) kz xz
      exact colour_down qp (old z hz kz)
    have safe : Settled_d M A H C X l Q := by
      intro z hz lz
      exact done z hz (fun xz => lz ((ord.mem (inf.1 z hz)).transitive y (gap z hz xz y xy) l ly))
    have now : Settled_d M A H C X i Q := fun z hz iz =>
      done z hz (fun xz => iz ((ord.mem (inf.1 z hz)).transitive x xz i ix))
    have qa := dec.sub Q qn
    have vs := ((pos.2.1 Q).mp qa).1.1 v next.1
    exact ⟨m, hm, (ord.mem hm).transitive x xm n nx, w, wp, ext, v, Q,
      (edge v Q).mpr ⟨vs, qn, (label v Q).mpr
        ⟨go qp pr, l, ord.transitive y hy l ly, next, safe⟩⟩, wv, qp,
      (task i Q).mpr ⟨hi, qa, (settled i Q).mpr now⟩⟩)
  refine ⟨q, hq, go qp (go pr rp), C, X, xd, mono, inf, fun i hi r hr rq => ?_⟩
  obtain_dep ⟨P, _, ip, L, below, lp⟩ := hit i (inf.1 i hi) r hr rq
  have yes := (settled i P).mp ((task i P).mp ip).2.2 i hi (KP.mem_irrefl_d kp i)
  exact ⟨L, below.1, ((pos.2.2.2 L r).mp below.2.2).2.2,
    colour_down ((pos.2.2.2 L P).mp lp).2.2 yes⟩

theorem homogeneous (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (hp : M.mem p A) (H : M.Domain) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ ∃ C X, (C = ω ∨ ∀ x, ¬ M.mem x C) ∧
      Homogeneous_d M ω A H C X q := by
  obtain_dep ⟨W, power⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨D, all, _⟩ := full_families Z hw power
  obtain_dep ⟨q, hq, qp, C, X, _, mono, hom⟩ := homogeneous_in Z (all_reservoirs Z hw all) hw pos hp H
  exact ⟨q, hq, qp, C, X, mono, hom⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
