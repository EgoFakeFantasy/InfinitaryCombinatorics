import Reaping

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate EvalSlot_d / evalSlot_m (J n i v) in M :=
  ⟪∀ f, entry_sat_l(f, i, J) → entry_sat_l(n, v, f)⟫

variable (M : Structure.{u}) in
set_predicate Diag_d / diag_m (J n y) in M :=
  ⟪∀ f i x, entry_sat_l(f, i, J) → i ∈ n → entry_sat_l(n, x, f) → x ∈ y⟫

variable {w k : M.Domain}

/-- For each n, bound the n-th values of all graphs assigned slots below n.
The slot injection need not be onto, even for an empty family. -/
theorem countable_bounds (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w) :
    SmallBounded pairs w k := by
  intro μ X lt size family
  obtain_dep ⟨u, hu⟩ := size
  obtain_dep ⟨v, hv⟩ := (one.2 μ (one.1.mem lt)).mp lt
  obtain_dep ⟨J, inj⟩ := ZF.exists_compositionInjection zf pairs hu hv
  let η := (Definable.nilEnv J).push J
  let ψ : BinarySchema 1 := { code := closedₛ diag_m (.bound 2) (.bound 1) .newest }
  have diag n y : ψ.denote η n y ↔ Diag_d M J n y :=
    readₛ diag_sat_l M Z.1 ((η.push n).push y) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g, fn, law⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := w) (Y := w) (by
    intro n hn
    let φ : BinarySchema 2 := { code := closedₛ evalSlot_m (.bound 3) (.bound 2) (.bound 1) .newest }
    have slot i x : φ.denote (η.push n) i x ↔ EvalSlot_d M J n i x :=
      readₛ evalSlot_sat_l M Z.1 (((η.push n).push i).push x) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨E, ev, spec⟩ := ZFC.uniformize_formula_l pairs Z φ (η.push n) (X := w) (Y := w) (by
      intro i hi
      by_cases taken : ∃ f, Entry_d M f i J
      · obtain_dep ⟨f, fi⟩ := taken
        obtain_dep ⟨x, hx, nx⟩ := (family f (inj.1.input_mem_of_pairMember fi)).2.2 n hn
        refine ⟨x, hx, (slot i x).mpr (fun a ai => ?_)⟩
        exact inj.2 f a i fi ai ▸ nx
      · exact ⟨i, hi, (slot i i).mpr (fun f fi => (taken ⟨f, fi⟩).elim)⟩)
    obtain_dep ⟨y, hy, bound⟩ := ZF.omega_prefix_bound_l zf hw ev hn
    refine ⟨y, hy, (diag n y).mpr ?_⟩
    intro f i x fi ilt nx
    obtain_dep ⟨a, _, ia⟩ := ev.2.2 i (inj.1.output_mem_of_pairMember fi)
    have eq := (family f (inj.1.input_mem_of_pairMember fi)).1.2 n a x
      ((slot i a).mp (spec i a ia) f fi) nx
    exact eq ▸ bound i a (Or.inl ilt) ia)
  refine ⟨g, fn, fun f hf => ?_⟩
  obtain_dep ⟨i, hi, fi⟩ := inj.1.2.2 f hf
  refine ⟨i, hi, fun n _ ilt x y nx ny => ?_⟩
  exact (diag n y).mp (law n y ny) f i x fi ilt nx

namespace Mathias

variable (M : Structure.{u}) in
set_predicate HomStep_d / homStep_m (J i p q) in M :=
  ⟪thin_sat_l(p, q) ∧ ∀ X, entry_sat_l(X, i, J) → pure_sat_l(X, q)⟫

/-- Thin one reservoir at each occupied slot. The diagonal of the
resulting chain works simultaneously for all sets in the family. -/
theorem countable_unsplit (hw : M.IsOmega w) {B} (size : M.CardinalLessOrEqual pairs B w) :
    Unsplit M w B := by
  obtain_dep ⟨J, inj⟩ := size
  obtain_dep ⟨A, T, t, pos⟩ := poset_exists Z w
  obtain_dep ⟨o, empty, ot⟩ := pos.2.2.2
  let η := (Definable.nilEnv J).push J
  let φ : UnarySchema (1+2) := { code := closedₛ homStep_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i x y : φ.denote ((η.push i).push x) y ↔ HomStep_d M J i x y :=
    readₛ homStep_sat_l M Z.1 (((η.push i).push x).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  have ht : M.mem t A := (order_top Z hw pos).2.1
  obtain_dep ⟨F, fn, zero, next⟩ := ZFC.indexed_choice_l pairs Z φ η hw ht (by
    intro i x _ hx
    obtain_dep ⟨s, a, xs, pool⟩ := (pos.1 x).mp hx
    by_cases taken : ∃ X, Entry_d M X i J
    · obtain_dep ⟨X, xi⟩ := taken
      obtain_dep ⟨b, hb, ba, side⟩ := thin_side Z hw X pool
      obtain_dep ⟨y, ys⟩ := (pairs).total s b
      refine ⟨y, (pos.1 y).mpr ⟨s, b, ys, hb⟩, (read i x y).mpr
        ⟨⟨s, a, s, b, xs, ys, ba⟩, fun Y yi => ?_⟩⟩
      have eq := inj.2 X Y i xi yi
      subst Y
      exact ⟨s, b, ys, side⟩
    · exact ⟨x, hx, (read i x x).mpr ⟨⟨s, a, s, a, xs, xs, fun _ h => h⟩,
        fun X xi => (taken ⟨X, xi⟩).elim⟩⟩)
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

  obtain_dep ⟨Y, sub, big, tail⟩ := diagonal Z hw pos fn (fun _ h => h) zero
    (fun i j x y ij ix jy => (rel x y).mp (chain i j x y ij ix jy)) ot
  refine ⟨Y, sub, big, fun X hx => ?_⟩
  obtain_dep ⟨i, hi, xi⟩ := inj.1.2.2 X hx
  obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i hi
  obtain_dep ⟨x, _, ix⟩ := fn.2.2 i hi
  obtain_dep ⟨y, _, jy⟩ := fn.2.2 j hj
  obtain_dep ⟨s, a, ys, side⟩ := ((read i x y).mp (next i j x y succ ix jy)).2 X xi
  obtain_dep ⟨n, hn, almost⟩ := tail j y s a jy ys
  exact ⟨n, hn, side.imp (fun left m hm nm => left m (almost m hm nm))
    (fun right m hm nm => right m (almost m hm nm))⟩

end Mathias

/-- A small reaping family alone settles both minima. -/
theorem small_br (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    {R} (sizeR : M.CardinalLessOrEqual pairs R k) (reap : ReapingFamily M w R) :
    LeastSize pairs k (UnboundedFamily pairs w) ∧ LeastSize pairs k (ReapingFamily M w) := by
  have lower := countable_bounds Z hw one
  have card := one.isCardinal zf pairs
  refine ⟨⟨card, unbounded_of_reaping Z hw one.1 sizeR reap, ?_⟩,
    ⟨card, ⟨R, sizeR, reap⟩, fun _ lt _ size => reaping_lower Z hw one.1 lower lt size⟩⟩
  · intro μ lt A size unb
    obtain_dep ⟨g, hg, bound⟩ := lower μ A lt size unb.1
    obtain_dep ⟨f, hf, no⟩ := unb.2 g hg
    exact no (Strict_d.le (bound f hf))

/-- Simultaneous small values from two families. Neither witness needs to
be an ultrafilter or a well-ordering of the final continuum. -/
theorem small_bsr (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    {S R} (sizeS : M.CardinalLessOrEqual pairs S k) (split : SplittingFamily M w S)
    (sizeR : M.CardinalLessOrEqual pairs R k) (reap : ReapingFamily M w R) :
    LeastSize pairs k (UnboundedFamily pairs w) ∧
    LeastSize pairs k (SplittingFamily M w) ∧ LeastSize pairs k (ReapingFamily M w) := by
  obtain ⟨ub, rp⟩ := small_br Z hw one sizeR reap
  refine ⟨ub, ⟨one.isCardinal zf pairs, ⟨S, sizeS, split⟩, ?_⟩, rp⟩
  rintro μ lt A ⟨f, hf⟩
  obtain_dep ⟨g, hg⟩ := (one.2 μ (one.1.mem lt)).mp lt
  exact (Mathias.countable_unsplit Z hw (ZF.exists_compositionInjection zf pairs hf hg)).not_splitting

end InfinitaryCombinatorics.CountableSupport
