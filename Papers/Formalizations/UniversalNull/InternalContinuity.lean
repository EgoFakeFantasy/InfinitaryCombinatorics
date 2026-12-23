import Formalizations.UniversalNull.OpenSelection
import Formalizations.UniversalNull.FiniteOpenCost

/-! Continuity from below is needed only for internally countable
families. Arbitrary external enumerations need not have this property. -/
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

variable {ι : Type*} {μ : Measure Bits} [IsProbabilityMeasure μ]
    {V : StandardWorld.{u}}

theorem finite_subunion_bound [Countable ι] {O : ι → Set Bits} {c : ℝ}
    (h : ∀ s : Finset ι, μ.real (⋃ i ∈ s, O i) ≤ c) :
    μ.real (⋃ i, O i) ≤ c := by
  classical
  let W (s : Finset ι) := ⋃ i ∈ s, O i
  have mo : Monotone W := fun _ _ e => iUnion₂_mono' fun i hi => ⟨i,e hi,Subset.rfl⟩
  have eq : (⋃ i, O i) = ⋃ s, W s := by
    refine Subset.antisymm (iUnion_subset fun i => ?_)
      (iUnion_subset fun s => iUnion₂_subset fun i _ => subset_iUnion O i)
    exact (show O i ⊆ W {i} by simp [W]).trans (subset_iUnion W _)
  have z : 0 ≤ c := (show 0 ≤ μ.real (W ∅) from ENNReal.toReal_nonneg).trans (h ∅)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) z).mp
  rw [eq,mo.measure_iUnion]
  exact iSup_le fun s => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) z).mpr (h s)

theorem small_precision {ε : ℝ} (h : 0 < ε) :
    ∃ k, (precision k : ℝ) < ε := by
  obtain ⟨k,g⟩ := small_budget (ENNReal.ofReal_pos.mpr h)
  exact ⟨k,by rw [precision_budget]; exact (ENNReal.lt_ofReal_iff_toReal_lt
    (by simp [budget])).mp g⟩

variable (r : Ruler V)

include r in
theorem Ruler.finite_union_bound (m : V.hasMeasure μ) {I} (size : V.atMost I V.w)
    {c : ℝ} (h : ∀ s : Finset (V.elements I),
      V.cost μ (⋃ i ∈ s, V.traceBits i.val) ≤ c) :
    V.cost μ (V.unionOf I) ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨k,b⟩ := small_precision e
  obtain ⟨O,j,f,l,d,p⟩ := r.selected_opens m size k
  letI : Countable (V.elements I) := Function.Injective.countable f
  apply (V.cost_le μ d (iUnion_mono fun i => (p i).2.1)).trans
  apply finite_subunion_bound
  intro s
  have g i : V.cost μ (O i) ≤ V.cost μ (V.traceBits i.val) + (precision (j i) : ℝ) :=
    (V.cost_le μ (p i).1 Subset.rfl).trans (p i).2.2
  rw [← V.cost_open (μ := μ) (V.finite_open (fun i => (p i).1) s)]
  exact (V.finite_cost (fun i => (p i).2.1) g s).trans
    (add_le_add (h s) ((price_tail_sum f l s).trans b.le))

theorem StandardWorld.price_mono (V : StandardWorld.{u}) (μ : Measure Bits)
    [IsProbabilityMeasure μ] {X Y} (s : V.model.MemberSubset X Y) :
    V.price μ X ≤ V.price μ Y := by
  apply V.cost_mono μ
  rintro _ ⟨i,m,k,rfl⟩
  exact ⟨i,m,s i k,rfl⟩

include r in
theorem Ruler.directed_cost (m : V.hasMeasure μ) {I X} (size : V.atMost I V.w)
    (un : V.model.IsUnionOf X I) (ne : ∃ i, V.model.mem i I)
    (dir : ∀ i, V.model.mem i I → ∀ j, V.model.mem j I →
      ∃ k, V.model.mem k I ∧ V.model.MemberSubset i k ∧ V.model.MemberSubset j k)
    {c : ℝ} (h : ∀ i, V.model.mem i I → V.price μ i ≤ c) :
    V.price μ X ≤ c := by
  classical
  unfold StandardWorld.price
  rw [V.trace_union un]
  apply r.finite_union_bound m size
  intro s
  suffices g : ∃ i, V.model.mem i I ∧ (⋃ j ∈ s, V.traceBits j.val) ⊆ V.traceBits i by
    obtain ⟨i,b,k⟩ := g
    exact (V.cost_mono μ k).trans (h i b)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,a⟩ := ne
    exact ⟨i,a,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨i,b,k⟩ := ih
    obtain ⟨z,a,u,v⟩ := dir j.val j.property i b
    refine ⟨z,a,?_⟩
    rw [Finset.set_biUnion_insert]
    apply union_subset
    · rintro _ ⟨x,p,d,rfl⟩
      exact ⟨x,p,u _ d,rfl⟩
    refine k.trans ?_
    rintro _ ⟨x,p,d,rfl⟩
    exact ⟨x,p,v _ d,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
