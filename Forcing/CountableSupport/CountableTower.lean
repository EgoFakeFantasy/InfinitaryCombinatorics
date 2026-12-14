import MillerBase

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω L : M.Domain}

include Z in
theorem tail_trans (hw : M.IsOmega ω) {X Y V} (sub : M.MemberSubset X ω)
    (xy : TailSub_d M ω X Y) (yv : TailSub_d M ω Y V) : TailSub_d M ω X V := by
  obtain_dep ⟨a, ha, h⟩ := xy
  obtain_dep ⟨b, hb, g⟩ := yv
  obtain_dep ⟨n, hn, an, bn⟩ := above_two Z hw ha hb
  refine ⟨n, hn, fun m hm nm => ?_⟩
  exact g m (h m hm (((hw.isOrdinal kp).mem (sub m hm)).transitive n nm a an))
    (((hw.isOrdinal kp).mem (sub m hm)).transitive n nm b bn)

include Z in
theorem tail_infinite (hw : M.IsOmega ω) {X Y} (big : InfiniteReal_d M ω X)
    (sub : M.MemberSubset Y ω) (tail : TailSub_d M ω X Y) : InfiniteReal_d M ω Y := by
  obtain_dep ⟨k, hk, fit⟩ := tail
  refine ⟨sub, fun i hi => ?_⟩
  obtain_dep ⟨j, hj, ij, kj⟩ := above_two Z hw hi hk
  obtain_dep ⟨x, hx, jx⟩ := big.2 j hj
  have tr := ((hw.isOrdinal kp).mem (big.1 x hx)).transitive j jx
  exact ⟨x, fit x hx (tr k kj), tr i ij⟩

namespace Mathias

variable (M : Structure.{u}) in
set_predicate Tracks_d / tracks_m (ω L o p) in M :=
  ⟪∃ a, kpair_sat_l(p, o, a) ∧ ∀ X ∈ L, ∃ Y ∈ L, tailSub_sat_l(ω, Y, a)⟫

variable (M : Structure.{u}) in
set_predicate IntersectStep_d / intersectStep_m (J i p q) in M :=
  ⟪thin_sat_l(p, q) ∧ ∀ X, entry_sat_l(X, i, J) → ∃ s b, kpair_sat_l(q, s, b) ∧ b ⊆ X⟫

/-- Every countable chain of infinite reals modulo finite has an infinite
pseudointersection. The empty chain is allowed. -/
theorem countable_tower (hw : M.IsOmega ω) (size : M.CardinalLessOrEqual pairs L ω)
    (inf : ∀ X, M.mem X L → InfiniteReal_d M ω X)
    (linear : ∀ X, M.mem X L → ∀ Y, M.mem Y L → TailSub_d M ω X Y ∨ TailSub_d M ω Y X) :
    ∃ Y, InfiniteReal_d M ω Y ∧ ∀ X, M.mem X L → TailSub_d M ω Y X := by
  obtain_dep ⟨J, inj⟩ := size
  obtain_dep ⟨A, T, t, pos⟩ := poset_exists Z ω
  obtain_dep ⟨o, empty, ot⟩ := pos.2.2.2
  have ht : M.mem t A := (order_top Z hw pos).2.1
  obtain_dep ⟨z, _, hz⟩ := hw.1.1
  let ρ := (((Definable.nilEnv o).push ω).push L).push o
  let θ : UnarySchema 3 := { code := closedₛ tracks_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨P, spec⟩ := ZF.separation_exists_d zf θ ρ A
  have valid p : M.mem p P ↔ M.mem p A ∧ Tracks_d M ω L o p :=
    (spec p).trans (and_congr Iff.rfl (readₛ tracks_sat_l M Z.1 (ρ.push p)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have init := (valid t).mpr ⟨ht, ω, ot, fun X hx => ⟨X, hx, z, hz, fun i hi _ => (inf X hx).1 i hi⟩⟩
  let η := (Definable.nilEnv J).push J
  let φ : UnarySchema (1+2) := { code := closedₛ intersectStep_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i p q : φ.denote ((η.push i).push p) q ↔ IntersectStep_d M J i p q :=
    readₛ intersectStep_sat_l M Z.1 (((η.push i).push p).push q) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, zero, next⟩ := ZFC.indexed_choice_l pairs Z φ η hw init (by
    intro i x hi hx
    obtain_dep ⟨xa, a, pair, active⟩ := (valid x).mp hx
    obtain_dep ⟨s, c, xs, pool⟩ := (pos.1 x).mp xa
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair xs
    by_cases taken : ∃ X, Entry_d M X i J
    case neg =>
      exact ⟨x, hx, (read i x x).mpr ⟨⟨o, a, o, a, pair, pair, fun _ h => h⟩,
        fun X xi => (taken ⟨X, xi⟩).elim⟩⟩
    obtain_dep ⟨X, xi⟩ := taken
    have xl := inj.1.input_mem_of_pairMember xi
    obtain_dep ⟨Y, yl, ya⟩ := active X xl
    have both : ∃ V, M.mem V L ∧ TailSub_d M ω V a ∧ TailSub_d M ω V X := by
      rcases linear X xl Y yl with xy | yx
      · exact ⟨X, xl, tail_trans Z hw (inf X xl).1 xy ya, z, hz, fun _ h _ => h⟩
      exact ⟨Y, yl, ya, yx⟩
    obtain_dep ⟨V, vl, va, vx⟩ := both
    obtain_dep ⟨b, cut⟩ := KP.intersection_exists_d kp a X
    have ba : M.MemberSubset b a := fun n h => ((cut n).mp h).1
    have vb : TailSub_d M ω V b := by
      obtain_dep ⟨u, hu, ha⟩ := va
      obtain_dep ⟨v, hv, hX⟩ := vx
      obtain_dep ⟨n, hn, un, vn⟩ := above_two Z hw hu hv
      refine ⟨n, hn, fun m hm nm => ?_⟩
      have tr := ((hw.isOrdinal kp).mem ((inf V vl).1 m hm)).transitive n nm
      exact (cut m).mpr ⟨ha m hm (tr u un), hX m hm (tr v vn)⟩
    have big := tail_infinite Z hw (inf V vl) (fun i h => pool.2.1 i (ba i h)) vb
    obtain_dep ⟨y, ys⟩ := (pairs).total o b
    have hy := (pos.1 y).mpr ⟨o, b, ys, pool.1, big.1, pool.2.2.1, big.2, fun n h => (empty n h).elim⟩
    refine ⟨y, (valid y).mpr ⟨hy, b, ys, fun _ _ => ⟨V, vl, vb⟩⟩,
      (read i x y).mpr ⟨⟨o, a, o, b, pair, ys, ba⟩, fun U ui => ?_⟩⟩
    have eq := inj.2 X U i xi ui
    subst U
    exact ⟨o, b, ys, fun m h => ((cut m).mp h).2⟩)
  let ψ : BinarySchema 0 := { code := closedₛ thin_m (.bound 1) .newest }
  have rel x y : ψ.denote (Definable.nilEnv A) x y ↔ Thin_d M x y :=
    readₛ thin_sat_l M Z.1 (((Definable.nilEnv A).push x).push y) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv A) hw fn (by
    intro x y z _ _ _ xy yz
    obtain_dep ⟨s, a, t, b, xs, yt, ba⟩ := (rel x y).mp xy
    obtain_dep ⟨u, c, v, d, yu, zv, dc⟩ := (rel y z).mp yz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M yt yu
    exact (rel x z).mpr ⟨s, a, v, d, xs, zv, fun n hn => ba n (dc n hn)⟩)
    (fun i j x y ij ix jy => (rel x y).mpr ((read i x y).mp (next i j x y ij ix jy)).1)

  obtain_dep ⟨Y, sub, big, tail⟩ := diagonal Z hw pos fn (fun x h => ((valid x).mp h).1) zero
    (fun i j x y ij ix jy => (rel x y).mp (chain i j x y ij ix jy)) ot
  refine ⟨Y, ⟨sub, big⟩, fun X hx => ?_⟩
  obtain_dep ⟨i, hi, xi⟩ := inj.1.2.2 X hx
  obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x, _, ix⟩ := fn.2.2 i hi
  obtain_dep ⟨y, _, jy⟩ := fn.2.2 j hj
  obtain_dep ⟨s, a, ys, ax⟩ := ((read i x y).mp (next i j x y succ ix jy)).2 X xi
  obtain_dep ⟨n, hn, almost⟩ := tail j y s a jy ys
  exact ⟨n, hn, fun m hm nm => ax m (almost m hm nm)⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
