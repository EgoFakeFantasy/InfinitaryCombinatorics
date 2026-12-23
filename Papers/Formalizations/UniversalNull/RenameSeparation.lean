import Formalizations.UniversalNull.RenameNull
import Formalizations.UniversalNull.IndexedSeparation

/-! An isomorphism identifies all Boolean names of arbitrary families,
their unions and the tests below each condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

universe v
variable {B : Type u} {C : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : B ≃o C) {A : RealFamily B} {t : CutTable B} {w : B}

include e in
theorem IndexedSeparation.rename {J : Type*} (h : IndexedSeparation B J) :
    IndexedSeparation C J := by
  obtain ⟨X,n,g⟩ := h.ordinary
  refine ⟨fun z => h.proper ?_,⟨fun i => (X i).rename e,fun i => ?_,?_⟩,?_⟩
  · simpa only [TopHomClass.map_top,BotHomClass.map_bot] using congrArg e.symm z
  · simpa only [TopHomClass.map_top] using RealFamily.rename_haar e (n i)
  · intro y a
    rw [← RealFamily.rename_union] at a
    have b := RealFamily.rename_haar e.symm a
    rw [RealFamily.rename_inv] at b
    apply e.symm.injective
    rw [g _ b,BotHomClass.map_bot]
  intro Y y r
  have k := h.universal (fun i => (Y i).rename e.symm) (e.symm y)
    (fun i => RealFamily.rename_cut e.symm (r i))
  rw [← RealFamily.rename_union] at k
  have w := RealFamily.rename_cut e k
  have eq : ((RealFamily.union Y).rename e.symm).rename e = RealFamily.union Y :=
    RealFamily.rename_inv e.symm _
  rwa [eq,e.apply_symm_apply] at w

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
