import Formalizations.UniversalNull.TrivialLevels
import Formalizations.UniversalNull.OrdinaryIdeals

/-! Tests at true agree with each of the two classical ideals.
The other Boolean condition has a vacuous cover requirement. -/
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

theorem plain_haar (A : RealFamily Prop) :
    A.NullAt (WindowBound.constant Prop cantorHaar) ⊤ ↔
    haarIdeal.Small (· ∈ plainSet A) := by
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  rw [← CutTable.fixed_bounds,plain_null _ _ (CutTable.fixed_valid _ _)]
  have e : (CutTable.fixed Prop cantorHaar).val = lawCuts cantorHaar := by
    funext W q
    simp [CutTable.fixed]
  rw [e]
  exact cutOuter_iff _ _

theorem plain_universal (A : RealFamily Prop) :
    A.CutNull ⊤ ↔ universalIdeal.Small (· ∈ plainSet A) := by
  refine Iff.trans (b := AllCutNull (plainSet A)) ?_ (allCutNull_iff _)
  constructor
  · intro h P p
    have d : (plainCuts P).Valid ⊤ := (plain_valid _).mpr p
    exact (plain_null _ _ d).mp (h _ d)
  intro h t d
  exact (plain_null _ _ d).mpr (h _ ((plain_valid t).mp d))

theorem plain_false (A : RealFamily Prop) : A.CutNull ⊥ := by
  intro t h
  apply RealFamily.null_of_levels h.diffuse
  intro j
  exact ⟨fun _ => ⊥,bot_le,fun _ _ h => h.1.1,fun _ h => h.1.elim,fun _ h => h.1.elim⟩

theorem plain_cases (v : Prop) : v = ⊤ ∨ v = ⊥ := by
  by_cases h : v <;> simp [h]

theorem plain_failure (J : Type) :
    (∃ A : J → RealFamily Prop,
      (∀ j, (A j).NullAt (WindowBound.constant Prop cantorHaar) ⊤) ∧
      ∀ v, (RealFamily.union A).NullAt (WindowBound.constant Prop cantorHaar) v → v = ⊥) ↔
    FailsUnion haarIdeal J := by
  simp only [plain_haar]
  constructor
  · rintro ⟨A,h,n⟩
    refine ⟨fun i => plainSet (A i),h,fun k => top_ne_bot (n ⊤ ?_)⟩
    rw [plain_haar,plain_union]
    exact k
  rintro ⟨F,h,g⟩
  refine ⟨fun i => plainName (F i),fun i => ?_,fun v k => ?_⟩
  · rw [plainSet_plainName]
    exact h i
  rcases plain_cases v with rfl|rfl
  · rw [plain_haar,plain_union] at k
    simp only [plainSet_plainName] at k
    exact (g k).elim
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
