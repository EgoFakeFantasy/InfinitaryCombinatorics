import MillerRun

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

variable {N J L K X H p q : M.Domain}

def Fusion (M : Structure.{u}) (S H q : M.Domain) : Prop :=
  ∀ x, M.mem x q ↔ M.mem x S ∧ InTree_d M H x

theorem nodes (pos : Poset_d pairs ω A T S) (front : Front_d pairs ω A N L)
    {t P} (e : Entry_d M t P L) : M.mem t S :=
  ((pos.2.1 P).mp (front.1 t P e).1).1.1 t (front.1 t P e).2.2.1

/-- At any fixed level every node is comparable with a label node of
that level and belongs to its associated tree. -/
theorem locate (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (run : Run pairs ω A T N J X H p) (fusion : Fusion M S H q)
    {i x} (il : Entry_d M i L H) (hx : M.mem x q) :
    ∃ t P, Entry_d M t P L ∧ M.mem x P ∧ (M.MemberSubset x t ∨ M.MemberSubset t x) := by
  obtain_dep ⟨xs, j, K, v, Q, jk, vq, xv⟩ := (fusion x).mp hx
  have below t P (e : Entry_d M t P L) (xt : M.MemberSubset x t) : M.mem x P :=
    ((pos.2.1 P).mp ((run.valid i L il).1 t P e).1).1.2 t
      ((run.valid i L il).1 t P e).2.2.1 x xs xt
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i (run.seq.input_mem_of_pairMember il)
      j (run.seq.input_mem_of_pairMember jk) with eq | ij | ji
  · have same := Z.1.eq_of_same_members i j eq
    subst j
    have e := run.seq.1.2 i L K il jk
    subst K
    exact ⟨v, Q, vq, below v Q vq xv, Or.inl xv⟩
  · obtain_dep ⟨t, P, tp, tv, sub⟩ := (run.chain i j L K ij il jk).2 v Q vq
    obtain ⟨hq, _, hv, _⟩ := (run.valid j K jk).1 v Q vq
    exact ⟨t, P, tp, sub x (((pos.2.1 Q).mp hq).1.2 v hv x xs xv),
      compare Z hw pos xs (nodes Z pos (run.valid i L il) tp) (nodes Z pos (run.valid j K jk) vq) xv tv⟩
  · obtain_dep ⟨t, P, tp, vt⟩ := (run.chain j i K L ji jk il).1 v Q vq
    exact ⟨t, P, tp, below t P tp (go xv vt), Or.inl (go xv vt)⟩

/-- Fuse by taking the downward closure of the selected nodes. The
successor requirement protects unboundedly many immediate successors
at each node, regardless of how sparse later fronts become. -/
theorem fuse (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (run : Run pairs ω A T N J X H p) :
    ∃ q, Fusion M S H q ∧ M.mem q A ∧ M.MemberSubset q p := by
  let ρ := (Definable.nilEnv H).push H
  let φ : UnarySchema 1 := { code := closedₛ inTree_m (.bound 1) .newest }
  obtain_dep ⟨q, spec⟩ := ZF.separation_exists_d zf φ ρ S
  have fusion : Fusion M S H q := fun x =>
    (spec x).trans (and_congr Iff.rfl (readₛ inTree_sat_l M Z.1 (ρ.push x) (.bound 1) .newest))
  obtain_dep ⟨o, empty, _⟩ := hw.1.1
  obtain_dep ⟨L, t, ol, root⟩ := run.start o empty
  have tp := (root t p).mpr ⟨rfl, rfl⟩
  have hp := ((run.valid o L ol).1 t p tp).1
  refine ⟨q, fusion, (pos.2.1 q).mpr ⟨⟨fun x hx => ((fusion x).mp hx).1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x hx y ys yx
    obtain_dep ⟨_, j, K, v, Q, jk, vq, xv⟩ := (fusion x).mp hx
    exact (fusion y).mpr ⟨ys, j, K, v, Q, jk, vq, go yx xv⟩
  · obtain_dep ⟨e, he, he'⟩ := ((pos.2.1 p).mp hp).2.1
    exact ⟨e, (fusion e).mpr ⟨((pos.2.1 p).mp hp).1.1 e he, o, L, t, p, ol, tp,
      fun i hi => (he' i hi).elim⟩, he'⟩
  · intro x hx
    obtain_dep ⟨_, i, B, s, P, ib, sp, xs⟩ := (fusion x).mp hx
    have hs := nodes Z pos (run.valid i B ib) sp
    refine ⟨s, (fusion s).mpr ⟨hs, i, B, s, P, ib, sp, fun _ h => h⟩, xs, ?_⟩
    intro n hn
    obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i (run.seq.input_mem_of_pairMember ib)
    obtain_dep ⟨K, _, jk⟩ := run.seq.2.2 j hj
    obtain_dep ⟨m, hm, nm, w, v, Q, ext, wv, vq⟩ :=
      (run.step i j B K succ ib jk).1 s P sp n hn
    obtain_dep ⟨l, hl, fn⟩ := (pos.1 s).mp hs
    obtain_dep ⟨k, w', hk, fn', ext'⟩ := ZF.fseq_end_exists_l pairs zf hw hl fn hm
    have same := fseq_end_rebuild_l pairs Z.1 ext ext'
    subst w'
    exact ⟨m, hm, nm, w, (fusion w).mpr ⟨(pos.1 w).mpr ⟨k, hk, fn'⟩, j, K, v, Q, jk, vq, wv⟩, ext⟩
  · intro x hx
    obtain_dep ⟨v, Q, vq, h, _⟩ := locate Z hw pos run fusion ol hx
    exact ((root v Q).mp vq).2 ▸ h

theorem strict_child {s a u} (ext : Fseq_end_d pairs ω u s a) :
    ¬ M.MemberSubset u s := by
  intro sub
  obtain_dep ⟨n, i, last⟩ := ext
  obtain_dep ⟨k, pair, hu⟩ := last.last_value
  exact KP.mem_irrefl_d kp i ((last.prefix_sequence.2.2.2 i).mpr ⟨a, k, pair, sub k hu⟩)

/-- No subtree can avoid the next front. Once it has gone one step
past the old splitting node, all further extensions follow a single
chosen successor until its next selected split. -/
theorem cross (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (run : Run pairs ω A T N J X H p) (fusion : Fusion M S H q)
    {i j r t P} (ij : M.SuccessorOf j i) (il : Entry_d M i L H) (jk : Entry_d M j K H)
    (hr : M.mem r A) (rq : M.MemberSubset r q) (tp : Entry_d M t P L) (tr : M.mem t r) :
    ∃ v Q, Entry_d M v Q K ∧ M.mem v r := by
  have tree := (pos.2.1 r).mp hr
  have front := run.valid i L il
  have next := run.valid j K jk
  have step := run.step i j L K ij il jk
  obtain_dep ⟨s, _, ts, split⟩ := tree.2.2 t tr
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨_, _, _, z, zr, sz⟩ := split o ho
  have tz := go ts (Fseq_end_d.subset_l pairs sz)
  have zs := tree.1.1 z zr
  have forced y (yr : M.mem y r) (zy : M.MemberSubset z y) :
      ∃ v Q a w, Entry_d M v Q K ∧ (M.MemberSubset y v ∨ M.MemberSubset v y) ∧
        Fseq_end_d pairs ω w t a ∧ M.MemberSubset w z ∧ M.MemberSubset w v ∧
        ∀ u R, Entry_d M u R K → M.MemberSubset w u → v = u := by
    obtain_dep ⟨v, Q, vq, _, comp⟩ := locate Z hw pos run fusion jk (rq y yr)
    obtain_dep ⟨_, t', P', a, w, e, ext, wv, _, uniq⟩ := step.2 v Q vq
    have vs := nodes Z pos next vq
    have hs := nodes Z pos front e
    have tv := go (Fseq_end_d.subset_l pairs ext) wv
    have cmp := comp.elim
      (fun yv => compare Z hw pos (nodes Z pos front tp) hs vs (go tz (go zy yv)) tv)
      (fun vy => compare Z hw pos (nodes Z pos front tp) hs (tree.1.1 y yr) (go tz zy) (go tv vy))
    have eq := cmp.elim (fun h => (front.2 t P t' P' tp e h).1)
      (fun h => (front.2 t' P' t P e tp h).1.symm)
    subst t'
    obtain_dep ⟨n, m, last⟩ := id ext
    obtain_dep ⟨l, hl, fv⟩ := (pos.1 v).mp vs
    have ws : M.mem w S := by
      have hn := last.source.1
      refine (pos.1 w).mpr ⟨n, hn, last.source.2.2.1, last.source.2.2.2, ?_⟩
      intro k hk
      obtain_dep ⟨x, kx⟩ := (last.source.2.2.2 k).mp hk
      obtain_dep ⟨b, code, bw⟩ := id kx
      exact ⟨x, fv.output_mem_of_pairMember (show M.PairMember pairs k x v from ⟨b, code, wv b bw⟩), kx⟩
    have wc := comp.elim (fun yv => compare Z hw pos zs ws vs (go zy yv) wv)
      (fun vy => compare Z hw pos zs ws (tree.1.1 y yr) zy (go wv vy))
    exact ⟨v, Q, a, w, vq, comp, ext,
      child Z hw pos zs ext (fun zt => strict_child Z sz (go zt ts)) wc, wv, uniq⟩
  obtain_dep ⟨v, Q, a, w, vq, _, tw, wz, _, uniq⟩ := forced z zr (fun _ h => h)
  refine ⟨v, Q, vq, reaches Z hw pos hr zr (nodes Z pos next vq) ?_⟩
  intro y yr zy
  obtain_dep ⟨u, R, b, w', ur, cmp, tw', wz', wu, _⟩ := forced y yr zy
  have same := siblings Z pos zs tw tw' wz wz'
  subst b
  have eq := fseq_end_rebuild_l pairs Z.1 tw tw'
  subst w'
  exact (uniq u R ur wu).symm ▸ cmp

end Miller

end InfinitaryCombinatorics.CountableSupport
