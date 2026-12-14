import MillerFusion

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

variable {N J L X H p q r : M.Domain}

variable (M : Structure.{u}) in
set_predicate Meets_d / meets_m (H r i) in M :=
  ⟪∃ L t P, entry_sat_l(i, L, H) ∧ entry_sat_l(t, P, L) ∧ t ∈ r⟫

/-- Induction is carried out in the ground over its own natural numbers. -/
theorem meets (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (run : Run pairs ω A T N J X H p) (fusion : Fusion M S H q)
    (hr : M.mem r A) (rq : M.MemberSubset r q) :
    ∀ i, M.mem i ω → Meets_d M H r i := by
  let ρ := ((Definable.nilEnv H).push H).push r
  let φ : UnarySchema 2 := { code := closedₛ meets_m (.bound 2) (.bound 1) .newest }
  have read i : φ.denote ρ i ↔ Meets_d M H r i :=
    readₛ meets_sat_l M Z.1 (ρ.push i) (.bound 2) (.bound 1) .newest
  apply hw.induction (Meets_d M H r)
  · obtain_dep ⟨C, hc⟩ := ZF.separation_exists_d zf φ ρ ω
    exact ⟨C, fun i => (hc i).trans (and_congr Iff.rfl (read i))⟩
  · intro o empty
    obtain_dep ⟨B, t, ob, root⟩ := run.start o empty
    have tp := (root t p).mpr ⟨rfl, rfl⟩
    obtain_dep ⟨e, he, _⟩ := ((pos.2.1 r).mp hr).2.1
    refine ⟨B, t, p, ob, tp, reaches Z hw pos hr he (nodes Z pos (run.valid o B ob) tp) ?_⟩
    intro y hy _
    obtain_dep ⟨v, Q, vq, _, comp⟩ := locate Z hw pos run fusion ob (rq y hy)
    exact ((root v Q).mp vq).1 ▸ comp
  · intro i hi ih j succ
    obtain_dep ⟨j', succ', hj'⟩ := hw.1.2 i hi
    have hj : M.mem j ω := Structure.SuccessorOf.eq Z.1 succ' succ ▸ hj'
    obtain_dep ⟨B, t, P, ib, tp, tr⟩ := ih
    obtain_dep ⟨K, _, jk⟩ := run.seq.2.2 j hj
    obtain_dep ⟨v, Q, vq, vr⟩ := cross Z hw pos run fusion succ ib jk hr rq tp tr
    exact ⟨K, v, Q, jk, vq, vr⟩

/-- Restricting to the node of the met front gives a common extension
with its label. Other labels cannot contribute any nodes above it. -/
theorem compatible (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (run : Run pairs ω A T N J X H p) (fusion : Fusion M S H q)
    (hr : M.mem r A) (rq : M.MemberSubset r q)
    {i t P} (il : Entry_d M i L H) (tp : Entry_d M t P L) (tr : M.mem t r) :
    Cmp_d M A T A r P := by
  obtain_dep ⟨B, hb, br, narrow⟩ := cone Z hw pos hr tr
  have front := run.valid i L il
  obtain ⟨hp, _, ht, _⟩ := front.1 t P tp
  have tree := (pos.2.1 P).mp hp
  refine ⟨B, ⟨hb, fun e => KP.mem_irrefl_d kp A (e ▸ hb), (pos.2.2.2 B r).mpr ⟨hb, hr, br⟩⟩,
    (pos.2.2.2 B P).mpr ⟨hb, hp, ?_⟩⟩
  intro x hx
  have xq := rq x (br x hx)
  have xs := ((fusion x).mp xq).1
  rcases narrow x hx with xt | tx
  · exact tree.1.2 t ht x xs xt
  obtain_dep ⟨v, Q, vq, xQ, comp⟩ := locate Z hw pos run fusion il xq
  have same : P = Q := by
    rcases comp with xv | vx
    · exact (front.2 t P v Q tp vq (go tx xv)).2
    · exact (compare Z hw pos (nodes Z pos front tp) (nodes Z pos front vq) xs tx vx).elim
        (fun tv => (front.2 t P v Q tp vq tv).2)
        (fun vt => (front.2 v Q t P vq tp vt).2.symm)
  exact same.symm ▸ xQ

theorem master (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (count : M.CardinalLessOrEqual pairs N ω) (closed : Closed (M := M) A S N)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ Mstr_d M A T A N q := by
  obtain_dep ⟨J, inj⟩ := count
  obtain_dep ⟨X, H, run⟩ := run_exists Z hw pos closed inj hp pn
  obtain_dep ⟨q, fusion, hq, qp⟩ := fuse Z hw pos run
  have nz : q ≠ A := fun e => KP.mem_irrefl_d kp A (e ▸ hq)
  refine ⟨q, ⟨hq, nz, (pos.2.2.2 q p).mpr ⟨hq, hp, qp⟩⟩, hq, nz, ?_⟩
  intro D dn dense r hr
  obtain_dep ⟨i, hi, di⟩ := inj.1.2.2 D dn
  obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨L, _, il⟩ := run.seq.2.2 i hi
  have rq := ((pos.2.2.2 r q).mp hr.2.2).2.2
  obtain_dep ⟨K, t, P, jk, tp, tr⟩ := meets Z hw pos run fusion hr.1 rq j hj
  exact ⟨P, ((run.step i j L K ij il jk).2 t P tp).1 D ⟨di, dense⟩,
    ((run.valid j K jk).1 t P tp).2.1, compatible Z hw pos run fusion hr.1 rq jk tp tr⟩

theorem proper (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) : Proper_d pairs ω A T A := by
  intro X hX
  obtain_dep ⟨C, hc, closed⟩ := club Z hw pos hX
  exact ⟨C, hc, fun N hn p pn hp _ => master Z hw pos (hc.members N hn).2 (closed N hn) hp pn⟩

theorem presentation : Definable.Presentation.{u} formula := by
  refine ⟨description, ?_⟩
  intro N C η h
  obtain_dep ⟨w, hw, pos⟩ := (formula_iff C η).mp h
  obtain ⟨pre, greatest⟩ := order_top C hw pos
  exact ⟨pre, greatest, w, hw, proper C hw pos⟩

/-- Every row, including the last one, is proper at arbitrary internal length. -/
theorem proper_iteration {ω γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
        (Definable.nilEnv ω) δ F G ∧ Entry_d M γ D F ∧ Entry_d M γ V G ∧
      ∀ α B R, Entry_d M α B F → Entry_d M α R G → Proper_d pairs ω B R B := by
  obtain_dep ⟨δ, b, F, G, D, V, succ, it, hd, hv⟩ := iteration Z hw ord
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections (Definable.nilEnv ω))
  exact ⟨δ, b, F, G, D, V, succ, it, hd, hv, row_iteration_proper_l Z hw rule pr it⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
