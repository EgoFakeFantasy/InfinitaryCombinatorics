import MillerProper
import MathiasReal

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

variable (M : Structure.{u}) in
set_predicate Reached_d / reached_m (P i) in M :=
  ⟪∃ s ∈ P, ∃ x, entry_sat_l(i, x, s)⟫

variable (M : Structure.{u}) in
set_predicate Fixes_d / fixes_m (P i x) in M :=
  ⟪∀ s ∈ P, ∀ y, entry_sat_l(i, y, s) → Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

variable (M : Structure.{u}) in
set_predicate Decides_d / decides_m (w i P) in M :=
  ⟪∃ x ∈ w, fixes_sat_l(P, i, x)⟫

variable (M : Structure.{u}) in
set_predicate Beats_d / beats_m (w f n P) in M :=
  ⟪∃ i ∈ w, n ∈ i ∧ ∃ x y, entry_sat_l(i, x, f) ∧ x ∈ y ∧ fixes_sat_l(P, i, y)⟫

variable {ω A T S P : M.Domain} {G : M.Domain → Prop}

/-- Every level is reached, by induction in the model. -/
theorem levels (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S) (hp : M.mem P A) :
    ∀ i, M.mem i ω → Reached_d M P i := by
  have tree := (pos.2.1 P).mp hp
  have push {s} (hs : M.mem s P) :
      ∃ u k, M.mem u P ∧ M.mem k ω ∧ (∀ i x, Entry_d M i x s → M.mem i k) ∧
        ∀ i, (M.mem i k ∨ i = k) → ∃ y, Entry_d M i y u := by
    obtain_dep ⟨t, ht, st, split⟩ := tree.2.2 s hs
    obtain_dep ⟨o, _, ho⟩ := hw.1.1
    obtain_dep ⟨a, _, _, u, hu, l, k, last⟩ := split o ho
    have len := last.prefix_sequence
    refine ⟨u, k, hu, len.1, ?_, ?_⟩
    · rintro i x ⟨p, pair, ps⟩
      exact (len.2.2.2 i).mpr ⟨x, p, pair, st p ps⟩
    · rintro i (ik | rfl)
      · obtain_dep ⟨y, p, pair, pt⟩ := (len.2.2.2 i).mp ik
        exact ⟨y, p, pair, Fseq_end_d.subset_l pairs
          (show Fseq_end_d pairs ω u t a from ⟨l, k, last⟩) p pt⟩
      · exact ⟨a, last.last_value⟩
  let ρ := (Definable.nilEnv P).push P
  let φ : UnarySchema 1 := { code := closedₛ reached_m (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Reached_d M P i :=
    readₛ reached_sat_l M Z.1 (ρ.push i) (.bound 1) .newest
  apply hw.induction (Reached_d M P)
  · obtain_dep ⟨C, hc⟩ := ZF.separation_exists_d zf φ ρ ω
    exact ⟨C, fun i => (hc i).trans (and_congr Iff.rfl (rel i))⟩
  · intro o empty
    obtain_dep ⟨s, hs, _⟩ := tree.2.1
    obtain_dep ⟨u, k, hu, hk, _, all⟩ := push hs
    obtain_dep ⟨z, hz, zw⟩ := hw.1.1
    have eq := Z.1.eq_of_same_members o z (fun i => ⟨fun h => (empty i h).elim, fun h => (hz i h).elim⟩)
    refine ⟨u, hu, all o ?_⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare o (eq.symm ▸ zw) k hk with e | ok | ko
    · exact Or.inr (Z.1.eq_of_same_members o k e)
    · exact Or.inl ok
    · exact (empty k ko).elim
  · rintro i hi ⟨s, hs, x, ix⟩ j succ
    obtain_dep ⟨u, k, hu, hk, dom, all⟩ := push hs
    have ik := dom i x ix
    obtain_dep ⟨l, il, hl⟩ := hw.1.2 i hi
    have hj : M.mem j ω := il.eq Z.1 succ ▸ hl
    have ord := hw.isOrdinal kp
    refine ⟨u, hu, all j ?_⟩
    rcases ord.wellOrder.linear.compare j hj k hk with e | jk | kj
    · exact Or.inr (Z.1.eq_of_same_members j k e)
    · exact Or.inl jk
    · rcases (succ k).mp kj with ki | eq
      · exact (KP.mem_irrefl_d kp k ((ord.mem hk).transitive i ik k ki)).elim
      · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members k i eq) ▸ ik)).elim

theorem decide (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    {s i x} (hp : M.mem P A) (hs : M.mem s P) (ix : Entry_d M i x s) :
    ∃ Q, M.mem Q A ∧ Entry_d M Q P T ∧ Fixes_d M Q i x := by
  obtain_dep ⟨Q, hq, sub, guide⟩ := cone Z hw pos hp hs
  refine ⟨Q, hq, (pos.2.2.2 Q P).mpr ⟨hq, hp, sub⟩, ?_⟩
  rintro t ht y ⟨p, pair, pt⟩
  rcases guide t ht with ts | st
  · obtain_dep ⟨_, _, fn⟩ := (pos.1 s).mp (((pos.2.1 P).mp hp).1.1 s hs)
    exact fn.1.2 i y x ⟨p, pair, ts p pt⟩ ix
  · obtain_dep ⟨_, _, fn⟩ := (pos.1 t).mp (((pos.2.1 Q).mp hq).1.1 t ht)
    obtain_dep ⟨q, qx, qs⟩ := ix
    exact fn.1.2 i y x ⟨p, pair, pt⟩ ⟨q, qx, st q qs⟩

theorem decide_dense (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {i} (hi : M.mem i ω) :
    ∃ P, G P ∧ Decides_d M ω i P := by
  let ρ := ((Definable.nilEnv ω).push ω).push i
  let φ : UnarySchema 2 := { code := closedₛ decides_m (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Decides_d M ω i p :=
    readₛ decides_sat_l M Z.1 (ρ.push p) (.bound 2) (.bound 1) .newest
  suffices ∃ p, G p ∧ φ.denote ρ p by
    obtain_dep ⟨p, hp, h⟩ := this
    exact ⟨p, hp, (read p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, hs, x, ix⟩ := levels Z hw pos hp i hi
  obtain_dep ⟨_, _, fn⟩ := (pos.1 s).mp (((pos.2.1 p).mp hp).1.1 s hs)
  obtain_dep ⟨q, hq, qp, fix⟩ := decide Z hw pos hp hs ix
  exact ⟨q, hq, qp, (read q).mpr ⟨x, fn.output_mem_of_pairMember ix, fix⟩⟩

/-- A splitting extension above level n gives a coordinate i > n whose
value is strictly larger than f(i). -/
theorem beat_dense (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) {f n} (fn : M.IsSetFunctionFromTo pairs f ω ω) (hn : M.mem n ω) :
    ∃ P, G P ∧ Beats_d M ω f n P := by
  let ρ := (((Definable.nilEnv ω).push ω).push f).push n
  let φ : UnarySchema 3 := { code := closedₛ beats_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Beats_d M ω f n p :=
    readₛ beats_sat_l M Z.1 (ρ.push p) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices ∃ p, G p ∧ φ.denote ρ p by
    obtain_dep ⟨p, hp, h⟩ := this
    exact ⟨p, hp, (read p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, hs, z, c, pair, cs⟩ := levels Z hw pos hp n hn
  have tree := (pos.2.1 p).mp hp
  obtain_dep ⟨t, ht, st, split⟩ := tree.2.2 s hs
  obtain_dep ⟨i, hi, ft⟩ := (pos.1 t).mp (tree.1.1 t ht)
  have ni := ft.input_mem_of_pairMember (show Entry_d M n z t from ⟨c, pair, st c cs⟩)
  obtain_dep ⟨x, hx, ix⟩ := fn.2.2 i hi
  obtain_dep ⟨y, _, xy, u, hu, _, k, last⟩ := split x hx
  have len : M.IsFiniteSequenceOfLength pairs ω t i :=
    ⟨hi, (hw.isOrdinal kp).mem hi, ft.1, ft.2.1⟩
  have eq := last.prefix_sequence.length_unique Z.1 len
  subst k
  obtain_dep ⟨q, hq, qp, fix⟩ := decide Z hw pos hp hu last.last_value
  exact ⟨q, hq, qp, (read q).mpr ⟨i, hi, ni, x, y, ix, xy, fix⟩⟩

variable (M : Structure.{u}) in
set_predicate Possible_d / possible_m (H i x) in M :=
  ⟪∀ p ∈ H, ∃ s ∈ p, entry_sat_l(i, x, s)⟫

include Z in
/- Form the generic branch by choosing values supported by every tree
in the filter. Dense decisions force all such choices to agree. -/
theorem possible_branch {N : Structure.{u}} (Z' : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H))
    (decisions : ∀ i, M.mem i ω → ∃ p, N.mem (j p) H ∧ Decides_d M ω i p)
    (level : ∀ r, M.mem r A → ∀ i, M.mem i ω → Reached_d M r i)
    (le : ∀ r p, Entry_d M r p T → M.MemberSubset r p) :
    let I := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ i v, Entry_d N i v g → Possible_d N H i v := by
  intro I
  let ρ := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := { code := closedₛ possible_m (.bound 2) (.bound 1) .newest }
  have read i x : φ.denote ρ i x ↔ Possible_d N H i x :=
    readₛ possible_sat_l N Z'.1 ((ρ.push i).push x) (.bound 2) (.bound 1) .newest
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  obtain_dep ⟨g, fn, law⟩ := ZFC.uniformize_formula_l I Z' φ ρ (X := j ω) (Y := j ω) (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := (full ω a).mp ha
    obtain_dep ⟨p, hp, x, hx, fix⟩ := decisions i hi
    refine ⟨j x, (full ω _).mpr ⟨x, hx, rfl⟩, (read _ _).mpr ?_⟩
    intro b hb
    obtain ⟨q, _, rfl⟩ := (full A b).mp (sub b hb)
    obtain_dep ⟨r, hr, rp, rq⟩ := gen.directed p q hp hb
    obtain_dep ⟨s, hs, y, iy⟩ := level r (gen.proper r hr).1 i hi
    have eq := fix s (le r p rp s hs) y iy
    subst y
    exact ⟨j s, (full q _).mpr ⟨s, le r q rq s hs, rfl⟩, (edge _ _ _).mp iy⟩)
  exact ⟨g, fn, fun i v iv => (read i v).mp (law i v iv)⟩

/-- Form the generic branch by choosing values supported by every tree
in the filter. Dense decisions force all such choices to agree. -/
theorem branch {N : Structure.{u}} (Z' : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Poset_d pairs ω A T S) (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H)) :
    let I := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ p i x, N.mem (j p) H → M.mem i ω → Fixes_d M p i x → Entry_d N (j i) (j x) g := by
  intro I
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  obtain_dep ⟨g, fn, law⟩ := possible_branch Z Z' j inj full sub gen
    (fun _ hi => decide_dense Z hw pos gen hi) (fun _ hp => levels Z hw pos hp)
    (fun r p rp => ((pos.2.2.2 r p).mp rp).2.2)
  refine ⟨g, fn, ?_⟩
  intro p i x hp hi fix
  obtain_dep ⟨v, hv, iv⟩ := fn.2.2 _ ((full ω _).mpr ⟨i, hi, rfl⟩)
  obtain ⟨y, _, rfl⟩ := (full ω v).mp hv
  obtain_dep ⟨t, ht, it⟩ := law _ _ iv _ hp
  obtain ⟨s, hs, rfl⟩ := (full p t).mp ht
  have eq := fix s hs y ((edge _ _ _).mpr it)
  exact eq ▸ iv

end Miller

end InfinitaryCombinatorics.CountableSupport
