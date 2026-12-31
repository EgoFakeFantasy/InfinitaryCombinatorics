import Formalizations.UniversalNull.OpenBasis
import Formalizations.UniversalNull.InternalContinuity
import Formalizations.UniversalNull.BalancedClass

/-! Internal Borel sets split the outer mass of every internal test.
Combined with the directed-union bound this gives a countably additive
probability on the full Borel sigma algebra of the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]
  (r : Ruler V)

include r in
theorem Ruler.balanced_union (m : V.hasMeasure μ) {I X} (size : V.atMost I V.w)
    (un : V.model.IsUnionOf X I)
    (g : ∀ i, V.model.mem i I → V.balanced μ (V.traceBits i)) :
    V.balanced μ (V.traceBits X) := by
  classical
  unfold StandardWorld.balanced
  rw [V.trace_union un,← le_sub_iff_add_le]
  apply r.finite_union_bound m size
  intro s
  have a : V.balanced μ (⋃ i ∈ s, V.traceBits i.val) := by
    induction s using Finset.induction_on with
    | empty => simpa using V.balanced_empty μ
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (g _ i.property).union ih
  have d : (⋃ i ∈ s, V.traceBits i.val) ⊆ V.unionOf I :=
    iUnion₂_subset fun i _ => subset_iUnion (fun j : V.elements I => V.traceBits j.val) i
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl
    (V.cost_mono μ (sdiff_subset_sdiff_right d))).trans a)

include r in
theorem Ruler.borel_price (m : V.hasMeasure μ) {X} (b : Borel_d V.pairing V.w V.P X) :
    V.balanced μ (V.traceBits X) := by
  obtain ⟨I,k⟩ := r.balanced_class m
  apply And.right ((k X).mp (b.2 I ?_))
  constructor
  · intro O o
    obtain ⟨S,u,a,g,_⟩ := V.open_basis o
    refine (k O).mpr ⟨o.1,r.balanced_union m a g ?_⟩
    intro W w
    obtain ⟨A,rfl⟩ := V.ordinary_window (u W w)
    exact V.balanced_window μ A
  constructor
  · intro A h B d
    refine (k B).mpr ⟨fun i g => ((d i).mp g).1,?_⟩
    rw [V.trace_diff d]
    exact ((k _).mp h).2.diff
  intro F s a Y d
  refine (k Y).mpr ⟨?_,r.balanced_union m a d fun i h => ((k i).mp (s i h)).2⟩
  intro i h
  obtain ⟨W,w,g⟩ := (d i).mp h
  exact ((k _).mp (s W w)).1 i g

include r in
theorem Ruler.price_difference (m : V.hasMeasure μ) {X Y W}
    (b : Borel_d V.pairing V.w V.P Y) (s : V.model.MemberSubset Y X)
    (k : ∀ i, V.model.mem i W ↔ V.model.mem i X ∧ ¬ V.model.mem i Y) :
    V.price μ Y + V.price μ W = V.price μ X := by
  have h := (r.borel_price m b).split (V.trace_sub X)
  rw [inter_eq_self_of_subset_right ((V.trace_subset b.1).mpr s),← V.trace_diff k] at h
  exact h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
