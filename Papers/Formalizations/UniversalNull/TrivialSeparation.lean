import Formalizations.UniversalNull.TrivialNull
import Formalizations.UniversalNull.CardinalConclusion

/-! An exact two-sided comparison with additivity of the ordinary
mathlib ideals, using the very same Boolean predicate as in the
forcing theorem. -/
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

theorem plain_closure (J : Type) :
    (∀ (A : J → RealFamily Prop) v, (∀ i, (A i).CutNull v) →
      (RealFamily.union A).CutNull v) ↔ ClosedUnion universalIdeal J := by
  constructor
  · intro h F k
    have b (i : J) : (plainName (F i)).CutNull ⊤ := by
      rw [plain_universal,plainSet_plainName]
      exact k i
    have e := (plain_universal _).mp (h _ ⊤ b)
    rw [plain_union] at e
    simpa only [plainSet_plainName] using e
  intro h A v k
  rcases plain_cases v with rfl|rfl
  · rw [plain_universal,plain_union]
    exact h _ (fun i => (plain_universal _).mp (k i))
  exact plain_false _

theorem plain_indexed_iff (J : Type) :
    IndexedSeparation Prop J ↔ FailsUnion haarIdeal J ∧ ClosedUnion universalIdeal J := by
  rw [← plain_failure,← plain_closure]
  exact ⟨fun h => ⟨h.ordinary,h.universal⟩,fun h => ⟨top_ne_bot,h.1,h.2⟩⟩

theorem indexed_additivity_iff :
    (∃ J : Type, IndexedSeparation Prop J) ↔
      additivity haarIdeal < additivity universalIdeal := by
  rw [strict_add_iff haar_admissible universal_admissible]
  exact exists_congr plain_indexed_iff

theorem cardinalGap_of_classical (h : additivity haarIdeal < additivity universalIdeal) :
    Boolean.sentence Prop cardinalGap = ⊤ := by
  obtain ⟨J,d⟩ := indexed_additivity_iff.mpr h
  exact d.cardinal_values

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
