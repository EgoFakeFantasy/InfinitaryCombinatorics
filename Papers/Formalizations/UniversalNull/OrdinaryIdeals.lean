import Formalizations.UniversalNull.AdditivityCriterion
import Formalizations.UniversalNull.FairUniqueness
import Formalizations.UniversalNull.ClopenCovers

/-! Identification with the original mathematical ideals. In the
universal ideal the null Borel hull may vary with the probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

open Cardinal SetIdeal Invariants

def haarIdeal : SetIdeal Bits where
  Small s := cantorHaar {x | s x} = 0
  empty_small := measure_empty
  subset_small h k := measure_mono_null k h
  union_small h k := measure_union_null h k

def universalIdeal : SetIdeal Bits where
  Small s := ∀ ν : Measure Bits, IsProbabilityMeasure ν → NoAtoms ν → ν {x | s x} = 0
  empty_small := fun _ _ _ => measure_empty
  subset_small h k := fun ν a b => measure_mono_null k (h ν a b)
  union_small h k := fun ν a b => measure_union_null (h ν a b) (k ν a b)

theorem haar_admissible : Admissible haarIdeal := by
  constructor
  · change cantorHaar univ ≠ 0
    simp
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  letI := Transport.null_singletons cantorHaar
  exact fun x => (measure_singleton (μ := cantorHaar) x)

theorem universal_admissible : Admissible universalIdeal := by
  constructor
  · intro h
    exact haar_admissible.1 (h cantorHaar inferInstance fairLaw.diffuse)
  intro x ν o n
  letI := Transport.null_singletons ν
  exact measure_singleton (μ := ν) x

theorem universal_outer_hulls (X : Set Bits) :
    universalIdeal.Small (· ∈ X) ↔ ∀ μ : Measure Bits, IsProbabilityMeasure μ →
      NoAtoms μ → ∃ Y, MeasurableSet Y ∧ X ⊆ Y ∧ μ Y = 0 := by
  refine ⟨fun h ν o n => ?_,fun h ν o n => ?_⟩
  · obtain ⟨V,k,t⟩ := hull_cofinal (μ := ν) (A := X) (h _ o n)
    exact ⟨hullSet V,hullSet_meas V,t,k.null⟩
  obtain ⟨Y,_,a,b⟩ := h ν o n
  exact measure_mono_null a b

theorem universal_chart_test (X : Set Bits) :
    universalIdeal.Small (· ∈ X) ↔
      ∀ (D : Set Bits) (f : Bits → Bits), MeasurableSet D → cantorHaar Dᶜ = 0 →
        Measurable f → D.InjOn f → (∀ T : Set Bits, MeasurableSet T →
          MeasurableSet (f '' (D ∩ T))) → cantorHaar (D ∩ f ⁻¹' X) = 0 := by
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  exact Transport.universal_iff_charts cantorHaar X

def sectionSet {J : Type} (F : Set (J × Bits)) (j : J) : Set Bits :=
  {x | (j,x) ∈ F}

def CodeGap (P : LawCuts) (J : Type) :=
  (∃ F : Set (J × Bits), (∀ j, CutOuter P (sectionSet F j)) ∧
    ¬ CutOuter P (⋃ j, sectionSet F j)) ∧
  ∀ F : Set (J × Bits), (∀ j, AllCutNull (sectionSet F j)) → AllCutNull (⋃ j, sectionSet F j)

theorem code_gap_iff {P : LawCuts} (valid : CutValid P) (fair : FairCuts P) (J : Type) :
    CodeGap P J ↔ FailsUnion haarIdeal J ∧ ClosedUnion universalIdeal J := by
  rw [(fair_cuts_iff P).mp ⟨valid,fair⟩]
  have e (S : Set Bits) : CutOuter (lawCuts cantorHaar) S ↔ haarIdeal.Small (· ∈ S) :=
    cutOuter_iff _ _
  have g (S : Set Bits) : AllCutNull S ↔ universalIdeal.Small (· ∈ S) := allCutNull_iff S
  unfold CodeGap
  simp only [e,g]
  constructor
  · rintro ⟨⟨F,k,h⟩,t⟩
    exact ⟨⟨sectionSet F,k,h⟩,fun f => t {p | p.2 ∈ f p.1}⟩
  rintro ⟨⟨f,k,h⟩,t⟩
  exact ⟨⟨{p | p.2 ∈ f p.1},k,h⟩,fun F => t (sectionSet F)⟩

theorem classical_strict_iff :
    additivity haarIdeal < additivity universalIdeal ↔
      ∃ P : LawCuts, CutValid P ∧ FairCuts P ∧ ∃ J : Type, CodeGap P J := by
  rw [strict_add_iff haar_admissible universal_admissible]
  constructor
  · rintro ⟨J,h⟩
    obtain ⟨d,f⟩ := (fair_cuts_iff _).mpr rfl
    exact ⟨_,d,f,J,(code_gap_iff d f J).mpr h⟩
  rintro ⟨P,d,f,J,g⟩
  exact ⟨J,(code_gap_iff d f J).mp g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
