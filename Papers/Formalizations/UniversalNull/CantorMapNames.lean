import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Formalizations.UniversalNull.KeyExchange

/-! The space of continuous maps on Cantor space is standard Borel,
and the injective maps form a Borel subset. This lets the same code
be used in every complete extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open TopologicalSpace

theorem compact_maps_polish (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] [SecondCountableTopology X] : PolishSpace C(X,X) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI : CompleteSpace X := inferInstance
  exact PolishSpace.mk

theorem cantor_maps_standard : StandardBorelSpace C(Bits,Bits) := by
  letI := compact_maps_polish Bits
  infer_instance

theorem cantor_maps_injective :
    MeasurableSet {F : C(Bits,Bits) | Function.Injective F} := by
  let Z (n : ℕ) := {v : C(Bits,Bits) × (Bits × Bits) |
    v.1 v.2.1 = v.1 v.2.2 ∧ v.2.1 n ≠ v.2.2 n}
  have closed (n) : IsClosed (Z n) := by
    have l : Continuous (fun v : C(Bits,Bits) × (Bits × Bits) => v.1 v.2.1) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have r : Continuous (fun v : C(Bits,Bits) × (Bits × Bits) => v.1 v.2.2) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    let g : C(Bits,Bits) × (Bits × Bits) → Bool × Bool := fun v => (v.2.1 n,v.2.2 n)
    have cg : Continuous g :=
      (((continuous_apply n).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply n).comp (continuous_snd.comp continuous_snd)))
    have h : IsClosed {z : Bool × Bool | z.1 ≠ z.2} :=
      isOpen_compl_iff.mp (isOpen_discrete _)
    exact (isClosed_eq l r).inter (h.preimage cg)
  have e : {F : C(Bits,Bits) | Function.Injective F} = ⋂ n, (Prod.fst '' Z n)ᶜ := by
    ext F
    rw [mem_iInter]
    constructor
    · rintro inj n ⟨⟨G,x,y⟩,⟨h,d⟩,rfl⟩
      exact d (congrFun (inj h) _)
    intro h x y eq
    funext i
    exact Classical.byContradiction fun ne => h i ⟨(F,x,y),⟨eq,ne⟩,rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun n =>
    (isClosedMap_fst_of_compactSpace _ (closed n)).isOpen_compl.measurableSet

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
