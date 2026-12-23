import Formalizations.UniversalNull.TupleTopology

/-! The actual complete embedding for a sampler born over an arbitrary
prefix, with the entire fixed algebra as range. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)


variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable (I : Type) [Fintype I]

abbrev movingGrove := (Grove.motion f).act.append (tupleMotion b a hb ha I)

structure GroveSampling (j : CompleteLatticeHom (TupleBA f I)
    (Extension (inputs b a I) (GroveBA f))) : Prop where
  inj : Function.Injective j
  read : ∀ p : FibreRow R T I, j (p.val f) = p.sample f (inputs b a I)
  fix : ∀ v, v ∈ range j ↔ ∀ g, (movingGrove f b a hb ha I).map g v = v

include hi hb ha in
theorem grove_sampling : ∃ j, GroveSampling f b a hb ha I j := by
  let l := FibreRow.val f (I := I)
  let r := fun p : FibreRow R T I => p.sample f (inputs b a I)
  let β := movingGrove f b a hb ha I
  have stable (p) (g) : β.map g (r p) = r p := p.invariant f b a hb ha g
  have d := invariant_span r β stable (sample_inside f b a hb ha hi)
  have pair (p q) : Disjoint (r p) (r q) ↔ Disjoint (l p) (l q) := by
    rw [disjoint_iff,disjoint_iff,← not_iff_not,← ne_eq,← ne_eq]
    change _ ↔ region ((p.block_open f).inter (q.block_open f)) ≠ ⊥
    rw [region_ne]
    exact sample_pairs f hi p q b a hb ha
  obtain ⟨u,h,s,ran⟩ := fixed_compare l r β.map (tuple_span f) stable d pair
  obtain ⟨j,e,_⟩ := fixed_column β.map β.one β.mul u s ran
  exact ⟨j,fun x y k => u.injective (by rw [← e,← e,k]),fun p => (e _).trans (h p),
    by rw [show ⇑j = ⇑u from funext e]; exact ran⟩

def groveJ := (grove_sampling f hi b a hb ha I).choose

theorem groveJ_inj : Function.Injective (groveJ f hi b a hb ha I) :=
  (grove_sampling f hi b a hb ha I).choose_spec.inj

theorem groveJ_fixed (v) :
    v ∈ range (groveJ f hi b a hb ha I) ↔ ∀ g, (movingGrove f b a hb ha I).map g v = v :=
  (grove_sampling f hi b a hb ha I).choose_spec.fix v

variable {I}

theorem groveJ_val (p : FibreRow R T I) :
    groveJ f hi b a hb ha I (p.val f) = p.sample f (inputs b a I) :=
  (grove_sampling f hi b a hb ha I).choose_spec.read p

theorem groveJ_read (p : FibreRow R T I) :
    sections (inputs b a I) (Grove f) (groveJ f hi b a hb ha I (p.val f)) =
      event _ _ (p.meas f) := by rw [groveJ_val,FibreRow.sample_eq]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
