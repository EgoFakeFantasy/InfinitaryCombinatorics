import Miller
import LabelledClub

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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Split_d / split_m (ω P t) in M using I :=
  ⟪∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧ (∃ u ∈ P, fseq_end_sat_l(ω, u, t, m))⟫

variable (M : Structure.{u}) in
set_predicate Narrow_d / narrow_m (P w Q) in M :=
  ⟪Q ⊆ P ∧ ∀ x ∈ Q, x ⊆ w ∨ w ⊆ x⟫

theorem go {s t u : M.Domain} (a : M.MemberSubset s t) (b : M.MemberSubset t u) :
    M.MemberSubset s u := fun i hi => b i (a i hi)

theorem compare (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {x y z} (hx : M.mem x S) (hy : M.mem y S) (hz : M.mem z S)
    (xz : M.MemberSubset x z) (yz : M.MemberSubset y z) :
    M.MemberSubset x y ∨ M.MemberSubset y x := by
  obtain_dep ⟨n, hn, fx⟩ := (pos.1 x).mp hx
  obtain_dep ⟨m, hm, fy⟩ := (pos.1 y).mp hy
  obtain_dep ⟨_, _, fz⟩ := (pos.1 z).mp hz
  exact ds_prefix_compare_l pairs Z.1 (hw.isOrdinal kp) hn hm fx fy fz.1 xz yz

/-- Two one-step extensions of a node on a common branch coincide. -/
theorem siblings (pos : Poset_d pairs ω A T S) {s u v a b z}
    (hz : M.mem z S) (su : Fseq_end_d pairs ω u s a) (sv : Fseq_end_d pairs ω v s b)
    (uz : M.MemberSubset u z) (vz : M.MemberSubset v z) : a = b := by
  obtain_dep ⟨_, _, fz⟩ := (pos.1 z).mp hz
  obtain_dep ⟨_, i, hu⟩ := su
  obtain_dep ⟨_, j, hv⟩ := sv
  have eq := hu.prefix_sequence.length_unique Z.1 hv.prefix_sequence
  subst j
  obtain_dep ⟨p, hp, pu⟩ := hu.last_value
  obtain_dep ⟨q, hq, qv⟩ := hv.last_value
  exact fz.1.2 i a b ⟨p, hp, uz p pu⟩ ⟨q, hq, vz q qv⟩

/-- Any proper extension of s comparable with s⌢a contains s⌢a. -/
theorem child (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) {s u a z}
    (hz : M.mem z S) (su : Fseq_end_d pairs ω u s a) (notSub : ¬ M.MemberSubset z s)
    (comp : M.MemberSubset z u ∨ M.MemberSubset u z) : M.MemberSubset u z := by
  classical
  rcases comp with zu | uz
  · obtain_dep ⟨n, hn, fz⟩ := (pos.1 z).mp hz
    have witness : ∃ p, M.mem p z ∧ ¬ M.mem p s := by
      apply Classical.byContradiction
      exact fun h => notSub (fun p hp => Classical.byContradiction (fun h' => h ⟨p, hp, h'⟩))
    obtain_dep ⟨p, hp, bad⟩ := witness
    obtain_dep ⟨i, x, pair⟩ := fz.1.1 p hp
    obtain_dep ⟨j, k, ext⟩ := su
    have edge := Fseq_end_d.entries_l pairs Z.1 (show Fseq_end_d pairs ω u s a from ⟨j, k, ext⟩)
      ext.prefix_sequence.2.2.2
    rcases (edge i x).mp ⟨p, pair, zu p hp⟩ with old | ⟨rfl, rfl⟩
    · obtain_dep ⟨q, hq, qs⟩ := old
      exact (bad (((pairs).unique pair hq).symm ▸ qs)).elim
    · intro r hr
      obtain_dep ⟨l, y, hy⟩ := ext.source.2.2.1.1 r hr
      rcases (edge l y).mp ⟨r, hy, hr⟩ with old | ⟨rfl, rfl⟩
      · obtain_dep ⟨q, hq, qs⟩ := old
        have il := (ext.prefix_sequence.2.2.2 l).mpr ⟨y, q, hq, qs⟩
        have hi := fz.input_mem_of_pairMember (show M.PairMember pairs i x z from ⟨p, pair, hp⟩)
        obtain_dep ⟨b, _, lb⟩ := fz.2.2 l ((((hw.isOrdinal kp).mem hn).transitive i hi) l il)
        obtain_dep ⟨v, code, hv⟩ := lb
        have same := ext.source.2.2.1.2 l b y ⟨v, code, zu v hv⟩ ⟨r, hy, hr⟩
        subst b
        exact (pairs).unique code hy ▸ hv
      · exact (pairs).unique pair hy ▸ hp
  · exact uz

/-- If every node above s is comparable with w, Miller splitting above
s forces w into the tree. This also applies to a subtree of a cone. -/
theorem reaches (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {P s w} (hp : M.mem P A) (hs : M.mem s P) (hwS : M.mem w S)
    (guide : ∀ z, M.mem z P → M.MemberSubset s z → M.MemberSubset z w ∨ M.MemberSubset w z) :
    M.mem w P := by
  have tree := (pos.2.1 P).mp hp
  obtain_dep ⟨t, ht, st, split⟩ := tree.2.2 s hs
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨a, ha, _, u, hu, su⟩ := split o ho
  obtain_dep ⟨b, _, ab, v, hv, sv⟩ := split a ha
  have down := tree.1.2
  rcases guide u hu (go st (Fseq_end_d.subset_l pairs su)) with uw | wu
  · rcases guide v hv (go st (Fseq_end_d.subset_l pairs sv)) with vw | wv
    · have eq := siblings Z pos hwS su sv uw vw
      exact (KP.mem_irrefl_d kp b (eq ▸ ab)).elim
    · exact down v hv w hwS wv
  · exact down u hu w hwS wu

variable (M : Structure.{u}) in
set_predicate Cone_d / cone_m (w s) in M := ⟪s ⊆ w ∨ w ⊆ s⟫

theorem cone_exact (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {P w} (hp : M.mem P A) (wp : M.mem w P) :
    ∃ Q, M.mem Q A ∧ ∀ x, M.mem x Q ↔ M.mem x P ∧ Cone_d M w x := by
  have tree := (pos.2.1 P).mp hp
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := { code := closedₛ cone_m (.bound 1) .newest }
  obtain_dep ⟨Q, spec⟩ := ZF.separation_exists_d zf φ ρ P
  have spec' x : M.mem x Q ↔ M.mem x P ∧ Cone_d M w x :=
    (spec x).trans (and_congr Iff.rfl (readₛ cone_sat_l M (ρ.push x) (.bound 1) .newest))
  have sub : M.MemberSubset Q P := fun x hx => ((spec' x).mp hx).1
  obtain_dep ⟨o, ho, empty⟩ := tree.2.1
  refine ⟨Q, (pos.2.1 Q).mpr ⟨⟨go sub tree.1.1, ?_⟩, ⟨o,
    (spec' o).mpr ⟨ho, Or.inl (fun i hi => (empty i hi).elim)⟩, empty⟩, ?_⟩,
    spec'⟩
  · intro x hx y hy yx
    refine (spec' y).mpr ⟨tree.1.2 x (sub x hx) y hy yx, ?_⟩
    rcases ((spec' x).mp hx).2 with xw | wx
    · exact Or.inl (go yx xw)
    · exact compare Z hw pos hy (tree.1.1 w wp) (tree.1.1 x (sub x hx)) yx wx
  · intro x hx
    have both : ∃ y, M.mem y P ∧ M.MemberSubset x y ∧ M.MemberSubset w y :=
      (((spec' x).mp hx).2).elim (fun xw => ⟨w, wp, xw, fun _ h => h⟩)
        (fun wx => ⟨x, sub x hx, fun _ h => h, wx⟩)
    obtain_dep ⟨y, hy, xy, wy⟩ := both
    obtain_dep ⟨t, ht, yt, split⟩ := tree.2.2 y hy
    refine ⟨t, (spec' t).mpr ⟨ht, Or.inr (go wy yt)⟩, go xy yt, fun i hi => ?_⟩
    obtain_dep ⟨a, ha, ia, u, hu, tu⟩ := split i hi
    exact ⟨a, ha, ia, u, (spec' u).mpr ⟨hu,
      Or.inr (go (go wy yt) (Fseq_end_d.subset_l pairs tu))⟩, tu⟩

theorem cone (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {P w} (hp : M.mem P A) (wp : M.mem w P) :
    ∃ Q, M.mem Q A ∧ Narrow_d M P w Q := by
  obtain_dep ⟨Q,hq,cut⟩ := cone_exact Z hw pos hp wp
  exact ⟨Q,hq,fun x hx => ((cut x).mp hx).1,fun x hx => ((cut x).mp hx).2⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
