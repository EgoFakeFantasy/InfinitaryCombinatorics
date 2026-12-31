import Formalizations.UniversalNull.ProbabilityCuts

/-! Classical interpretation of the internal open-cover test.
The set X may be completely arbitrary. The measure on X denotes
outer measure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

def CutOuter (P : LawCuts) (X : Set Bits) : Prop :=
  ∀ j, ∃ S : Set Window, ⊥ ∈ S ∧
    (∀ W ∈ S, ∀ V ∈ S, W ⊔ V ∈ S) ∧
    (∀ W ∈ S, P W (precision j)) ∧ ∀ x ∈ X, ∃ W ∈ S, x ∈ W

theorem CutOuter.of_zero [IsFiniteMeasure μ] {X : Set Bits} (n : μ X = 0) :
    CutOuter (lawCuts μ) X := by
  obtain ⟨V,k,h⟩ := hull_cofinal n
  intro j
  let S : Set Window := {W | ∃ n, W ≤ V j n}
  refine ⟨S,⟨0,bot_le⟩,?_,?_,?_⟩
  · rintro W ⟨a,b⟩ T ⟨c,d⟩
    exact ⟨max a c,sup_le (b.trans (k.2 j (le_max_left _ _)))
      (d.trans (k.2 j (le_max_right _ _)))⟩
  · rintro W ⟨a,b⟩
    exact (lawCuts_precision _ _ _).mpr
      ((measure_mono (SetLike.coe_subset_coe.mpr b)).trans (k.1 j a))
  intro x hx
  obtain ⟨n,t⟩ := mem_iUnion.mp (mem_iInter.mp (h hx) j)
  exact ⟨V j n,⟨n,le_rfl⟩,t⟩

theorem CutOuter.zero [IsFiniteMeasure μ] {X : Set Bits} (h : CutOuter (lawCuts μ) X) :
    μ X = 0 := by
  classical
  by_contra d
  obtain ⟨j,b⟩ := small_budget (pos_iff_ne_zero.mpr d)
  obtain ⟨S,z,g,k,t⟩ := h j
  let f (n) := if windowAt n ∈ S then windowAt n else ⊥
  let V (n) := (Finset.range n).sup f
  have m : Monotone (fun n => (V n : Set Bits)) :=
    fun _ _ l => SetLike.coe_subset_coe.mpr (Finset.sup_mono (Finset.range_mono l))
  have i (n) : V n ∈ S := by
    unfold V
    induction Finset.range n using Finset.induction_on with
    | empty => simpa using z
    | @insert x A a ih =>
      rw [Finset.sup_insert]
      exact g _ (by unfold f; split <;> assumption) _ ih
  have l : X ⊆ ⋃ n, (V n : Set Bits) := by
    intro x hx
    obtain ⟨W,s,r⟩ := t x hx
    obtain ⟨n,rfl⟩ := windowAt_surj W
    have u : f n ≤ V (n+1) := Finset.le_sup (f := f) (Finset.mem_range.mpr n.lt_succ_self)
    rw [show f n = windowAt n from if_pos s] at u
    exact mem_iUnion.mpr ⟨_,u r⟩
  apply b.not_ge
  apply (measure_mono l).trans
  rw [m.measure_iUnion]
  exact iSup_le fun n => (lawCuts_precision _ _ _).mp (k _ (i n))

theorem cutOuter_iff (μ : Measure Bits) [IsFiniteMeasure μ] (X : Set Bits) :
    CutOuter (lawCuts μ) X ↔ μ X = 0 := ⟨CutOuter.zero,CutOuter.of_zero⟩

def AllCutNull (X : Set Bits) := ∀ P, CutValid P → CutOuter P X

theorem allCutNull_iff (X : Set Bits) :
    AllCutNull X ↔ ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → μ X = 0 := by
  refine ⟨fun h μ _ _ => (h _ (lawCuts_valid μ)).zero,fun h P d => ?_⟩
  obtain ⟨μ,o,n,rfl⟩ := d.realize
  exact CutOuter.of_zero (h μ o n)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
