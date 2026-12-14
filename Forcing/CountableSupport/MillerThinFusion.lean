import MillerProper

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
set_predicate Eligible_d / eligible_m (E i y) in M :=
  ⟪∃ v Q, kpair_sat_l(y, v, Q) ∧ entry_sat_l(i, Q, E)⟫

variable {W E t p : M.Domain}

/-- W records admissible pairs (splitting node, condition). A task can
discard children, provided it admits refinements along unboundedly
many of them. No density hypothesis on the tasks is needed. -/
theorem thin_fusion (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (root : Entry_d M t p W)
    (valid : ∀ u P, Entry_d M u P W → M.mem P A ∧ M.mem u P ∧ Split_d pairs ω P u)
    (step : ∀ u P, Entry_d M u P W → ∀ i, M.mem i ω → ∀ n, M.mem n ω →
      ∃ m, M.mem m ω ∧ M.mem n m ∧ ∃ w, M.mem w P ∧ Fseq_end_d pairs ω w u m ∧
        ∃ v Q, Entry_d M v Q W ∧ M.MemberSubset w v ∧ M.MemberSubset Q P ∧ Entry_d M i Q E) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧
      ∀ i, M.mem i ω → ∀ r, M.mem r A → M.MemberSubset r q →
        ∃ Q, M.mem Q A ∧ Entry_d M i Q E ∧ Cmp_d M A T A r Q := by
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  obtain ⟨hp, ht, split⟩ := valid t p root
  obtain_dep ⟨X, H, run, tasks⟩ := run_guided Z hw (J := o) (E := E) root ht split hp hp (by
    intro i hi L lw front
    let η := ((Definable.nilEnv E).push E).push i
    let φ : UnarySchema 2 := { code := closedₛ eligible_m (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨D, sep⟩ := ZF.separation_exists_d zf φ η W
    have ok y : M.mem y D ↔ M.mem y W ∧ Eligible_d M E i y :=
      (sep y).trans (and_congr Iff.rfl (readₛ eligible_sat_l M Z.1 (η.push y)
        (.bound 2) (.bound 1) .newest))
    obtain_dep ⟨K, kd, good, advance⟩ := advance_thin Z hw pos front i (W := D) (J := o) (by
      intro u P up n hn
      obtain_dep ⟨a, pair, al⟩ := id up
      obtain_dep ⟨m, hm, nm, w, wp, ext, v, Q, vq, wv, qp, iq⟩ :=
        step u P ⟨a, pair, lw a al⟩ i hi n hn
      obtain ⟨hq, hv, branch⟩ := valid v Q vq
      obtain_dep ⟨y, code, yw⟩ := vq
      refine ⟨m, hm, nm, w, wp, ext, y, (ok y).mpr ⟨yw, v, Q, code, iq⟩,
        v, Q, code, hq, hq, hv, branch, wv, ?_, u, P, m, up, wp, ext, qp⟩
      rintro C ⟨⟨x, _, xo⟩, _⟩
      exact (empty x xo).elim)
    refine ⟨K, fun y hy => ((ok y).mp (kd y hy)).1, good, advance, ?_⟩
    rintro v Q ⟨y, pair, yk⟩
    obtain_dep ⟨u, P, up, hit⟩ := ((ok y).mp (kd y yk)).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair up
    exact hit)
  obtain_dep ⟨q, fusion, hq, qp⟩ := fuse Z hw pos run
  refine ⟨q, hq, qp, fun i hi r hr rq => ?_⟩
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨K, v, Q, jk, vq, vr⟩ := meets Z hw pos run fusion hr rq j hj
  exact ⟨Q, ((run.valid j K jk).1 v Q vq).1, tasks i j K ij jk v Q vq,
    compatible Z hw pos run fusion hr rq jk vq vr⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
