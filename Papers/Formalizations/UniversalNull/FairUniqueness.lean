import Formalizations.UniversalNull.ProbabilityCuts
import Formalizations.UniversalNull.OrdinaryUnion

/-! The fair predicate uses only upper bounds for cylinders. By
finite additivity and normalization these determine the product
measure uniquely. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

def FairCuts (P : LawCuts) := ∀ j W, Narrow j W → P W (precision j)

theorem fairCuts_haar : FairCuts (lawCuts cantorHaar) := fun j W e =>
  (lawCuts_precision _ _ _).mpr (narrow_haar _ _ e)

theorem fair_window_le [IsProbabilityMeasure μ] (h : FairCuts (lawCuts μ)) (W : Window) :
    μ (W : Set Bits) ≤ cantorHaar (W : Set Bits) := by
  obtain ⟨j,k⟩ := window_determined W
  let J := restrictBits (j+1) '' (W : Set Bits)
  let t (i : J) := restrictBits (j+1) ⁻¹' {i.val}
  have c (i : J) : IsClopen (t i) :=
    (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)
  have e : (W : Set Bits) = ⋃ i : J, t i := by
    ext x
    refine ⟨fun hx => mem_iUnion.mpr ⟨⟨_,mem_image_of_mem _ hx⟩,rfl⟩,fun hx => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,yw,a⟩ := i.property
    have z : restrictBits (j+1) x = restrictBits (j+1) y :=
      (show restrictBits (j+1) x = i.val from hi).trans a.symm
    exact (k x y (mem_prefixCell.mp z)).mpr yw
  have d : Pairwise (fun i n : J => Disjoint (t i) (t n)) := by
    intro i n ne
    exact Set.disjoint_left.mpr fun x a b =>
      ne (Subtype.ext ((show restrictBits (j+1) x = i.val from a).symm.trans b))
  rw [e]
  apply (measure_iUnion_le _).trans
  rw [measure_iUnion d (fun i => (c i).isOpen.measurableSet)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have a : Narrow j ⟨t i,c i⟩ := by
    intro n l x p y q
    exact congrFun ((show restrictBits (j+1) x = i.val from p).trans
      (show restrictBits (j+1) y = i.val from q).symm) ⟨n,Nat.lt_succ_of_le l⟩
  exact ((lawCuts_precision μ j _).mp (h j _ a)).trans_eq (cantorHaar_prefix _ _).symm

theorem fair_unique [IsProbabilityMeasure μ] (h : FairCuts (lawCuts μ)) :
    μ = cantorHaar := by
  apply ext_of_generate_finite clopenRing clopen_generate clopen_ring.isSetSemiring.isPiSystem
  · intro s hs
    have t := (show IsClopen s from hs).compl.isOpen.measurableSet
    refine le_antisymm (fair_window_le h ⟨s,hs⟩) ?_
    have e (ν : Measure Bits) [IsProbabilityMeasure ν] : ν s = 1 - ν sᶜ := by
      simpa using measure_compl t (measure_ne_top ν _)
    rw [e cantorHaar,e μ]
    exact tsub_le_tsub_left (fair_window_le h ⟨sᶜ,(show IsClopen s from hs).compl⟩) _
  simp

theorem fair_cuts_iff (P : LawCuts) :
    CutValid P ∧ FairCuts P ↔ P = lawCuts cantorHaar := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨μ,o,n,rfl⟩ := d.realize
    rw [fair_unique h]
  rintro rfl
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  exact ⟨lawCuts_valid _,fairCuts_haar⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
