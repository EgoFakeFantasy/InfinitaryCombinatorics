import InfinitaryCombinatorics.MAD.WeakTightTest
import InfinitaryCombinatorics.Filters.Borel

/-!
# The Borel test for finite-square-like MAD ideals

Definition 23(3) and Corollary 28 of Brendle–Guzmán–Hrušák–Raghavan,
arXiv:2206.14936. Transport WT to the actual Cantor coding on ℕ.
This implication uses only the Borel special case, not large-cardinal
determinacy, and is specific to AD-generated ideals.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MeasureTheory MADTheory

/-- Finiteness in a countable row is a Borel operation on Borel predicates. -/
theorem finite_test {Y : Type} [Countable Y] (P : (ℕ → Bool) → Y → Prop)
    (hp : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | {i | P x i}.Finite} := by
  classical
  have eq : {x | {i | P x i}.Finite} =
      ⋃ F : Finset Y, ⋂ i, ⋂ (_ : i ∉ F), {x | P x i}ᶜ := by
    ext x
    constructor
    · intro h
      have hf : {i | P x i}.Finite := h
      exact mem_iUnion.mpr ⟨hf.toFinset,mem_iInter.mpr fun i =>
        mem_iInter.mpr fun hn hi => hn (hf.mem_toFinset.mpr hi)⟩
    intro h
    obtain ⟨F,hF⟩ := mem_iUnion.mp h
    exact F.finite_toSet.subset fun i hi => by_contra fun hn =>
      (mem_iInter.mp (mem_iInter.mp hF i) hn) hi
  rw [eq]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => (hp i).compl

theorem infinite_test {Y : Type} [Countable Y] (P : (ℕ → Bool) → Y → Prop)
    (hp : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | {i | P x i}.Infinite} :=
  (finite_test P hp).compl

abbrev wtIndex := Denumerable.eqv (ℕ × ℕ × ℕ)
abbrev wtNat := wtIdeal.pushforward wtIndex

theorem wtNat_admissible : Admissible wtNat := by
  refine ⟨wt_admissible.1.pushforward wtIndex,fun n => ?_⟩
  exact wt_finite ((finite_singleton n).preimage wtIndex.injective.injOn)

theorem wtNat_equiv : Katetov wtNat wtIdeal ∧ Katetov wtIdeal wtNat := by
  refine ⟨⟨wtIndex,fun _ h => h⟩,⟨wtIndex.symm,fun s hs => ?_⟩⟩
  change wtIdeal.Small (fun p => wtIndex.symm (wtIndex p) ∈ s)
  apply wtIdeal.subset_small hs
  intro p hp
  change wtIndex.symm (wtIndex p) ∈ s at hp
  rwa [Equiv.symm_apply_apply] at hp

theorem wtNat_borel : MeasurableSet (codes wtNat) := by
  let P (x : ℕ → Bool) (n : ℕ) (t : ℕ × ℕ) := x (wtIndex (n,t)) = true
  have bit (n : ℕ) (t : ℕ × ℕ) : MeasurableSet {x | P x n t} :=
    ((isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun x : ℕ → Bool => x (wtIndex (n,t))) from
        continuous_apply _)).measurableSet
  have eq : codes wtNat =
      (⋂ n : ℕ, {x | {i | {j | P x n (i,j)}.Infinite}.Finite}) ∩
        {x | {n | {t | P x n t}.Infinite}.Finite} := by
    ext x
    rw [mem_inter_iff,mem_iInter]
    exact wt_small {p | x (wtIndex p) = true}
  rw [eq]
  refine MeasurableSet.inter (MeasurableSet.iInter (fun n => ?_)) ?_
  · exact finite_test _ fun i => infinite_test _ fun j => bit n (i,j)
  exact finite_test _ fun n => infinite_test _ (bit n)

theorem wtNat_analytic : AnalyticSet (codes wtNat) := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact wtNat_borel.analyticSet

/-- Only test against Borel ideals. -/
def BorelSquareLike (J : SetIdeal ℕ) : Prop :=
  ∀ I : SetIdeal ℕ, Admissible I → MeasurableSet (codes I) →
    ¬ Katetov finiteSquare I → ¬ Katetov J I

/-- The analytic-ideal quantifier of Definition 23(3). -/
def FiniteSquareLike (J : SetIdeal ℕ) : Prop :=
  ∀ I : SetIdeal ℕ, Admissible I → AnalyticSet (codes I) →
    ¬ Katetov finiteSquare I → ¬ Katetov J I

theorem FiniteSquareLike.borel {J : SetIdeal ℕ} (h : FiniteSquareLike J) :
    BorelSquareLike J := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact fun I hi hm => h I hi hm.analyticSet

theorem BorelSquareLike.weaklyTight {A : Set (Set ℕ)} (h : BorelSquareLike (generatedIdeal A))
    (ha : R0.AlmostDisjoint A) : WeaklyTight A := by
  apply (MADTheory.weaklyTight_iff_not_wt ha).mpr
  intro bad
  exact h wtNat wtNat_admissible wtNat_borel
    (fun k => wt_weakP.not_finiteSquare (k.trans wtNat_equiv.1)) (bad.trans wtNat_equiv.2)

theorem FiniteSquareLike.weaklyTight {A : Set (Set ℕ)} (h : FiniteSquareLike (generatedIdeal A))
    (ha : R0.AlmostDisjoint A) : WeaklyTight A :=
  h.borel.weaklyTight ha

end InfinitaryCombinatorics.SetIdeal
