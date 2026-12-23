import Formalizations.UniversalNull.HaarLibraryNull
import Formalizations.UniversalNull.FinalExtension

/-! In the very same generic extension the lower cardinal is the
repository's CantorMass.Add_d and the higher one is the first failure
of closure for all atomless measures of this extension. -/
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

variable (V : StandardWorld.{u})

theorem StandardWorld.library_unbounded (F : V.model.Domain) :
    CantorMass.Unbounded_d V.pairing V.w V.P F ↔ V.breaks V.haarNull F := by
  obtain ⟨X,s⟩ := KP.exists_union V.kp F
  constructor
  · intro h
    refine ⟨fun Y m => (V.library_null Y).mp (h.1 Y m),fun k => ?_⟩
    apply (CantorMass.union_iff V.zfc h.1 s).mp h
    apply (V.library_null X).mpr
    refine ⟨?_,?_⟩
    · intro x a
      obtain ⟨Y,m,l⟩ := (s x).mp a
      exact (h.1 Y m).1 _ l
    rwa [V.trace_union (X := X) (F := F) s]
  rintro ⟨a,b⟩
  apply (CantorMass.union_iff V.zfc (A := F) (fun Y m => (V.library_null _).mpr (a Y m)) s).mpr
  intro h
  apply b
  rw [← V.trace_union (X := X) (F := F) s]
  exact ((V.library_null _).mp h).2

theorem StandardWorld.library_add (a : V.model.Domain) :
    CantorMass.Add_d V.pairing V.w V.P a ↔ V.addsAt V.haarNull a := by
  unfold CantorMass.Add_d StandardWorld.addsAt StandardWorld.atMost
  simp only [V.library_unbounded]

theorem library_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧ V.model = G.extension U ∧
      V.model.Models combinedTheory ∧
      ∃ a b, CantorMass.Add_d V.pairing V.w V.P a ∧
        V.addsAt (fun X => ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ →
          V.hasMeasure μ → V.outer μ X = 0) b ∧ V.model.mem a b := by
  obtain ⟨G,U,V,g,_,e,_,z,_,a,b,m,n,h⟩ := final_extension
  exact ⟨G,U,V,g,e,z,a,b,(V.library_add a).mpr m,n,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
