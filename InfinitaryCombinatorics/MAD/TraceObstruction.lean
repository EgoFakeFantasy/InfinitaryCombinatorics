import InfinitaryCombinatorics.MAD.ActiveGenerators
import InfinitaryCombinatorics.MAD.TraceMaximumLemma

/-!
# A trace criterion for positive selection

Fix a base ideal J and a domain T. The components are pairwise orthogonal
ideals. An old almost disjoint family consists of subsets of T. Only the
J-positive members need to be assigned to components.

Failure of selection for some old family of size at most θ is equivalent
to three tests on the components alone. The proof does not use any
hypothesis about the size of θ relative to the continuum.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal

variable {ι : Type} {K : ι → SetIdeal ℕ} {J : SetIdeal ℕ} {T : Set ℕ}
  {θ : Cardinal.{0}}

def OrthogonalIdeals (K : ι → SetIdeal ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ a : Set ℕ, (K i).Small (· ∈ a) →
    ∀ b : Set ℕ, (K j).Small (· ∈ b) → (a ∩ b).Finite

def componentSets (K : ι → SetIdeal ℕ) : Set (Set ℕ) :=
  {s | ∃ i, (K i).Small (· ∈ s)}

def activeTraces (K : ι → SetIdeal ℕ) (J : SetIdeal ℕ) (T : Set ℕ) : Set ι :=
  {i | TraceActive (K i) J T}

/-- No finite union of component sets captures T modulo J, at most θ
components are active and each active component has a maximum trace. -/
def TraceObstruction (K : ι → SetIdeal ℕ) (J : SetIdeal ℕ) (T : Set ℕ)
    (θ : Cardinal.{0}) : Prop :=
  Positive (generatedMod J (componentSets K)) T ∧ #(activeTraces K J T) ≤ θ ∧
    ∀ i ∈ activeTraces K J T, HasTraceMaximum (K i) J T

def PositiveSelection (K : ι → SetIdeal ℕ) (J : SetIdeal ℕ) (T : Set ℕ)
    (θ : Cardinal.{0}) : Prop :=
  ∀ A : Set (Set ℕ), ADFamily A → #A ≤ θ → (∀ a ∈ A, a ⊆ T) →
    (∀ a ∈ A, Positive J a → a ∈ componentSets K) →
    Positive (generatedMod J A) T →
    ∃ Z ⊆ T, Positive (generatedMod J A) Z ∧ Z ∈ componentSets K

/-- From a failed selection, each component has a finite union of
old members representing all its traces. Distinct active components
require distinct positive old members. -/
theorem traceObstruction_of_failure (hj : Admissible J)
    (orth : OrthogonalIdeals K) (hp : ∀ i, PIdeal (K i))
    (fail : ¬ PositiveSelection K J T θ) : TraceObstruction K J T θ := by
  unfold PositiveSelection at fail
  push Not at fail
  obtain ⟨A,ha,le,sub,assigned,pos,no⟩ := fail
  let E := {a ∈ A | Positive J a}
  have acts := adMod_active hj ha
  have incl : E ⊆ A := fun _ h => h.1
  have sm (s : Set ℕ) (hs : s ∈ componentSets K) :
      (generatedMod J E).Small (· ∈ (s ∩ T : Set ℕ)) := by
    unfold E
    rw [generatedMod_active]
    by_contra large
    obtain ⟨i,hi⟩ := hs
    exact no _ inter_subset_right large ⟨i,(K i).subset_small hi fun _ m => m.1⟩

  have rep (i) : HasTraceMaximum (K i) J T ∧
      (TraceActive (K i) J T ↔ ∃ a ∈ E, (K i).Small (· ∈ a)) := by
    refine acts.maximum_of_small_traces hj (hp i) ?_ (fun s hs => sm s ⟨i,hs⟩)
    intro a ma
    refine ⟨sub a ma.1,?_⟩
    obtain ⟨j,hj'⟩ := assigned a ma.1 ma.2
    by_cases eq : j = i
    · exact Or.inl (eq ▸ hj')
    exact Or.inr (orth j i eq a hj')
  refine ⟨?_,?_,fun i _ => (rep i).1⟩
  · have hle : PcfProject.Ideal.Le (generatedMod J (componentSets K))
        ((generatedMod J E).localize (· ∈ T)) :=
      generatedMod_le_iff.mpr
        ⟨fun q hq => le_generatedMod J E _ (J.subset_small hq fun _ m => m.1),sm⟩
    intro bad
    apply pos
    rw [← generatedMod_active J A]
    exact (generatedMod J E).subset_small (hle _ bad) fun _ m => ⟨m,m⟩
  choose f mem small using fun i : activeTraces K J T => (rep i.val).2.mp i.property
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have fin := orth _ _ ne _ (small i) _ (small j)
    rw [eq,inter_self] at fin
    exact (mem j).2 (hj.finite_small fin)
  have subr : range f ⊆ A := range_subset_iff.mpr fun i => incl (mem i)
  exact (mk_range_eq f inj).symm.trans_le ((mk_le_mk_of_subset subr).trans le)

/-- The maximal traces themselves form a counterexample. In particular
the old family can have exactly one representative per active component. -/
theorem TraceObstruction.representatives (obs : TraceObstruction K J T θ)
    (hj : Admissible J) (orth : OrthogonalIdeals K) :
    ∃ D : activeTraces K J T → Set ℕ, ADFamily (range D) ∧
      (∀ i, D i ⊆ T ∧ (K i.val).Small (· ∈ D i) ∧ Positive J (D i)) ∧
      generatedMod J (range D) =
        generatedMod J {s ∈ componentSets K | s ⊆ T} := by
  choose D sub hs top using fun i : activeTraces K J T => obs.2.2 i.val i.property
  have pos (i) : Positive J (D i) := by
    obtain ⟨s,small,large⟩ := i.property
    intro bad
    apply large
    apply J.subset_small (J.union_small (top i s small) bad)
    exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨m,h⟩
  refine ⟨D,⟨?_,?_⟩,fun i => ⟨sub i,hs i,pos i⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ fin
    exact pos i (hj.finite_small fin)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact orth _ _ (fun eq => ne (congrArg D (Subtype.ext eq))) _ (hs i) _ (hs j)
  let L := generatedMod J (range D)
  have left : PcfProject.Ideal.Le L (generatedMod J {s ∈ componentSets K | s ⊆ T}) := by
    refine generatedMod_le_iff.mpr ⟨le_generatedMod _ _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact generatedMod_mem J ⟨⟨i.val,hs i⟩,sub i⟩
  have right : PcfProject.Ideal.Le (generatedMod J {s ∈ componentSets K | s ⊆ T}) L := by
    refine generatedMod_le_iff.mpr ⟨le_generatedMod _ _,?_⟩
    rintro s ⟨⟨i,small⟩,incl⟩
    by_cases miss : J.Small (· ∈ s)
    · exact le_generatedMod _ _ _ miss
    let j : activeTraces K J T :=
      ⟨i,s,small,fun h => miss (J.subset_small h fun _ m => ⟨m,incl m⟩)⟩
    apply L.subset_small (L.union_small (le_generatedMod _ _ _ (top j s small))
      (generatedMod_mem J (mem_range_self j)))
    exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨⟨m,incl m⟩,h⟩
  exact PcfProject.Ideal.ext (fun q => ⟨left q,right q⟩)

theorem TraceObstruction.not_selection (obs : TraceObstruction K J T θ)
    (hj : Admissible J) (orth : OrthogonalIdeals K) : ¬ PositiveSelection K J T θ := by
  obtain ⟨D,ad,spec,eq⟩ := obs.representatives hj orth
  have hle : PcfProject.Ideal.Le (generatedMod J (range D))
      (generatedMod J (componentSets K)) := by
    refine generatedMod_le_iff.mpr ⟨le_generatedMod _ _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact generatedMod_mem J ⟨i.val,(spec i).2.1⟩
  intro sel
  obtain ⟨Z,sub,pos,mem⟩ := sel (range D) ad (mk_range_le.trans obs.2.1)
    (by rintro _ ⟨i,rfl⟩; exact (spec i).1)
    (by rintro _ ⟨i,rfl⟩ _; exact ⟨i.val,(spec i).2.1⟩)
    (fun bad => obs.1 (hle _ bad))
  rw [eq] at pos
  exact pos (generatedMod_mem J ⟨mem,sub⟩)

theorem positiveSelection_iff (hj : Admissible J)
    (orth : OrthogonalIdeals K) (hp : ∀ i, PIdeal (K i)) :
    PositiveSelection K J T θ ↔ ¬ TraceObstruction K J T θ :=
  ⟨fun sel obs => obs.not_selection hj orth sel,
    fun no => Classical.byContradiction fun fail => no (traceObstruction_of_failure hj orth hp fail)⟩

end InfinitaryCombinatorics.MADTheory
