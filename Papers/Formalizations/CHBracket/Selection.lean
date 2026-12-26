import Formalizations.CHBracket.OneStep
import Formalizations.CHBracket.TestPool

/-!
# Connecting the diagonal recursion to the graph family

The hypotheses on the terminal point refer only to its possible
outcomes and to countably many actual earlier rows. The witnesses
obtained below are vertices in the original colouring.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Filter Cardinal Forcing
noncomputable section

/-- Closure of the generated filter under intersections indexed by ω₁. -/
def Common (U : Filter V) : Prop :=
  ∀ L : OmegaOne → Set V, (∀ j, L j ∈ U) → (⋂ j, L j) ∈ U

variable {I V Q G C : Type} [LinearOrder I] [LinearOrder V] [Preorder Q]
    {π : ℕ → I} {f : Z → Z → C}

/-- A condition can be restricted to a prescribed iterated perfect set. -/
def CanRestrict (π : ℕ → I) (P : Chart Q) : Prop :=
  ∀ J, Iterated π J → ∃ q, P.possible q ⊆ range J

/-- A countable list of old rows and one terminal condition may be
simultaneously traced to actual rows. No graph or palette occurs here. -/
def Reflects (O : Observations V Q G C) (U : Filter V) (c : PairColoring V C) : Prop :=
  ∀ q, ∀ B : Set V, B.Countable → ∀ L ∈ U,
    ∃ j ∈ L, O.active j ∧ O.label j ∈ O.chart.possible q ∧
      ∀ i ∈ B, i < j ∧ (O.label j,c.color i j) ∈ O.outcome i q

/-- All tests in a reservoir can be scheduled on unboundedly many targets. -/
def Frequent (V₀ : OmegaOne → Tests) : Prop :=
  ∀ T : Sacks.Poset, ∀ ν : OmegaOne, ∃ η ≥ ν, PerfectFibers (V₀ η) T

theorem pair_size : #(OmegaOne × OmegaOne) = ℵ₁ := by
  rw [mk_prod,lift_id,size_one,mul_eq_self aleph0_lt_aleph_one.le]

theorem frequent_of_pool (pool : OmegaOne → TestPool.Net)
    (covers : ∀ g, ∃ i, TestPool.Captures (pool i) g) :
    ∃ V₀, Frequent V₀ := by
  have eq : #((OmegaOne × OmegaOne) × OmegaOne) = #OmegaOne := by
    rw [mk_prod,lift_id,lift_id,pair_size,size_one,mul_eq_self aleph0_lt_aleph_one.le]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let V₀ (η : OmegaOne) := TestPool.compile (pool (e.symm η).1.1) (pool (e.symm η).1.2)
  refine ⟨V₀,fun T ν => ?_⟩
  obtain ⟨i,j,h⟩ := TestPool.reservoir pool covers T
  have unb : ∃ k, ν ≤ e ((i,j),k) := by
    by_contra! bad
    let g (k : OmegaOne) : Iio ν := ⟨e ((i,j),k),bad k⟩
    have inj : Function.Injective g := fun _ _ h =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val h))
    have l := (mk_le_of_injective inj).trans (le_aleph0_iff_set_countable.mpr (pred_countable ν))
    rw [size_one] at l
    exact aleph0_lt_aleph_one.not_ge l
  obtain ⟨k,hk⟩ := unb
  exact ⟨_,hk,by simpa only [V₀,Equiv.symm_apply_apply] using h⟩

/-- The actual data prepared before using the later Sacks coordinate.
The edges use the original colouring c. -/
structure Prepared (c : PairColoring V C) where
  points : OmegaOne → V
  mono : StrictMono points
  colors : C × C
  sets : OmegaOne → Set X
  closed : ∀ i, IsClosed (sets i)
  dense : ∀ T : Sacks.Poset, ∀ ν, ∃ η ≥ ν, ∃ S : Sacks.Poset, S ≤ T ∧ S.val ⊆ sets η
  edges : ∀ i j, i < j → ∀ z ∈ sets i, z ∈ sets j →
    c.color (points i) (points j) = colors.1 ∨ c.color (points i) (points j) = colors.2

namespace GraphData
variable (K₀ : GraphData π f) {O : Observations V Q G C} {U : Filter V}
  {A : ProductPartition Q C} {c : PairColoring V C}

theorem select_vertices [Nonempty V] (common : Common U)
    (locality : A.Local O.chart f) (transfer : Transfers O U A)
    (reflects : Reflects O U c) (restricts : CanRestrict π O.chart) (V₀ : OmegaOne → Tests) :
    ∃ s : OmegaOne → V, StrictMono s ∧
      (∀ i, O.label (s i) ∈ K₀.KV (V₀ i)) ∧
      ∀ i j, i < j → K₀.Phi (O.label (s i)) (O.label (s j)) (c.color (s i) (s j)) := by
  choose start hs using fun i => restricts (K₀.slice (V₀ i)) (K₀.slice_iterated (V₀ i))
  have incl (i) (q) (le : q ≤ start i) : O.chart.possible q ⊆ K₀.KV (V₀ i) :=
    (O.chart.mono le).trans (hs i)
  let D : Diagonal V Q G := {
    rule := O.front.rule
    start := start
    large := U
    common := common
    valid := fun v => O.active v ∧ O.label v ∈ K₀.K
    target := fun i v => O.label v ∈ K₀.KV (V₀ i)
    edge := fun v w => K₀.Phi (O.label v) (O.label w) (c.color v w)
    demand := K₀.Demand O
    mono := fun _ _ _ l => K₀.demand_mono O l
    add := fun j q l g => K₀.add_vertex locality transfer
      ((incl j q l).trans (K₀.KV_sub _)) g
    reflect_point := by
      intro η h q l held L old
      have : Countable (Iio η) := (pred_countable η).to_subtype
      obtain ⟨j,hj,ac,hq,links⟩ := reflects q _ (countable_range h) L old
      refine ⟨j,hj,⟨ac,K₀.KV_sub _ (incl η q l hq)⟩,incl η q l hq,fun i => ?_⟩
      obtain ⟨lt,hit⟩ := links _ (mem_range_self i)
      exact ⟨lt,held i _ hit⟩
  }
  obtain ⟨s,mono,prop,links⟩ := D.sequence
  exact ⟨s,mono,fun i => (prop i).2,links⟩

include K₀ in
theorem prepare [Nonempty V] (common : Common U)
    (locality : A.Local O.chart f) (transfer : Transfers O U A)
    (reflects : Reflects O U c) (restricts : CanRestrict π O.chart)
    {V₀ : OmegaOne → Tests} (freq : Frequent V₀) : Nonempty (Prepared c) := by
  obtain ⟨s,mono,inside,links⟩ :=
    K₀.select_vertices common locality transfer reflects restricts V₀
  let E (i : OmegaOne) := {z | (z,O.label (s i)) ∈ K₀.R}
  refine ⟨⟨s,mono,K₀.d,E,?_,?_,?_⟩⟩
  · intro i
    exact K₀.closed_R.preimage
      (show Continuous (fun z : X => (z,O.label (s i))) from continuous_id.prodMk continuous_const)
  · intro T ν
    obtain ⟨η,hη,fibers⟩ := freq T ν
    obtain ⟨S,le,sub⟩ := K₀.perfect_section fibers (inside η)
    exact ⟨η,hη,S,le,fun _ hz => sub _ hz⟩
  · intro i j l z hi hj
    exact K₀.same_graph hi hj (links i j l)

end GraphData
end
end InfinitaryCombinatorics.Formalizations.CHBracket
