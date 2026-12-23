import Formalizations.UniversalNull.BalancedClass
import CantorBook

/-! Every internal open set is the directed union of a countable
internal family of clopens. The count is the one from CantorBook. -/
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

theorem StandardWorld.windows_countable : V.atMost V.C V.w :=
  CantorMass.countable_book V.zfc V.windows.1 V.windows.2.1
    (fun X => (V.clopen_iff X).symm)

theorem StandardWorld.open_basis {X} (o : CantorMass.Open_d V.model V.w V.P X) :
    ∃ I, V.model.MemberSubset I V.C ∧ V.atMost I V.w ∧ V.model.IsUnionOf X I ∧
      (∃ i, V.model.mem i I) ∧
      ∀ i, V.model.mem i I → ∀ j, V.model.mem j I →
        ∃ k, V.model.mem k I ∧ V.model.MemberSubset i k ∧ V.model.MemberSubset j k := by
  obtain ⟨I,g⟩ := subordinate_windows V.zfc V.C X
  have u : V.model.MemberSubset I V.C := fun i m => ((g i).mp m).1
  refine ⟨I,u,CantorMass.trans V.zfc (CantorMass.inc V.zfc u) V.windows_countable,
    ?_,⟨V.E,(g _).mpr ⟨V.windows.2.2.2.1,fun i m => (V.windows.2.2.1 i m).elim⟩⟩,?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨n,a,d⟩ := o.2 i h
      obtain ⟨W,t⟩ := CantorMass.tube V.zfc V.P n i
      exact ⟨W,(g W).mpr ⟨(V.clopen_iff _).mp (CantorMass.clopen_tube a t),
        fun y m => d _ ((t y).mp m).1 ((t y).mp m).2⟩,
        (t i).mpr ⟨o.1 i h,CantorMass.agree_self _ _⟩⟩
    rintro ⟨W,m,d⟩
    exact ((g W).mp m).2 i d
  intro i a j b
  obtain ⟨W,rfl⟩ := V.ordinary_window (u i a)
  obtain ⟨L,rfl⟩ := V.ordinary_window (u j b)
  have e := (V.join_iff W L (W ⊔ L)).mpr rfl
  exact ⟨_,(g _).mpr ⟨V.win_mem _,fun x l => ((e x).mp l).elim
    (((g _).mp a).2 x) (((g _).mp b).2 x)⟩,
    fun x k => (e x).mpr (.inl k),fun x k => (e x).mpr (.inr k)⟩

variable {μ : Measure Bits} [IsProbabilityMeasure μ]

theorem StandardWorld.price_window (W : Window) :
    V.price μ (V.win W) = μ.real (W : Set Bits) := by
  rw [StandardWorld.price,StandardWorld.cost,V.window_mass]
  rfl

theorem StandardWorld.price_zero (X : V.model.Domain) :
    V.price μ X = 0 ↔ V.outer μ (V.traceBits X) = 0 :=
  V.cost_eq_zero μ

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
