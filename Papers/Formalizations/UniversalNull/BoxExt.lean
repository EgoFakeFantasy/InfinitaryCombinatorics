import Formalizations.UniversalNull.InitialForward

/-! Full finite tuple cylinders determine finite measures. The index
type may be empty and the keys need not be bounded. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MeasurableSpace
variable [Fintype J]

def boxes (J : Type) := range (rectangle (ι := J))

theorem box_measurable {D : Type} [MeasurableSpace D] (f : D → J → Input)
    (h : ∀ c, MeasurableSet (f ⁻¹' rectangle c)) : Measurable f := by
  apply Measurable.of_eval
  intro i
  apply measurable_iff_le_map.mpr
  apply generates.ge.trans
  apply iSup_le
  intro n U hU
  change MeasurableSet {y : D | f y i ∈ U}
  let C := {c : J → Cell // rectangle c ⊆ {y | y i ∈ U}}
  have e : {y : D | f y i ∈ U} = ⋃ c : C, f ⁻¹' rectangle c.val := by
    apply Subset.antisymm _ (iUnion_subset fun c _ hz => c.property hz)
    intro y hy
    refine mem_iUnion.mpr ⟨⟨fun k => slot n (f y k),?_⟩,fun _ _ => rfl⟩
    intro z hz
    exact slot_atom n (f y i) U hU hy (hz i trivial)
  rw [e]
  exact MeasurableSet.iUnion fun c => h c.val

theorem boxes_generate (J : Type) [Fintype J] :
    (inferInstance : MeasurableSpace (J → Input)) = generateFrom (boxes J) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · have h := @box_measurable J _ (J → Input) (generateFrom (boxes J)) id
      (fun c => measurableSet_generateFrom (show rectangle c ∈ boxes J from ⟨c,rfl⟩))
    exact fun _ m => h m
  rintro _ ⟨c,rfl⟩
  exact rectangle_meas c

theorem boxes_pi (J : Type) : IsPiSystem (boxes J) := by
  rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ ⟨y,hc,hd⟩
  let f := fun i => slot (max (c i).1 (d i).1) (y i)
  refine ⟨f,Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨fun i _ => (truncate (le_max_left _ _) (hz i trivial)).trans (hc i trivial),
      fun i _ => (truncate (le_max_right _ _) (hz i trivial)).trans (hd i trivial)⟩
  intro z hz i _
  change code (max (c i).1 (d i).1) (z i) = code (max (c i).1 (d i).1) (y i)
  rcases le_total (c i).1 (d i).1 with h|h
  · rw [max_eq_right h]
    exact (show code (d i).1 (z i) = (d i).2 from hz.2 i trivial).trans
      (show code (d i).1 (y i) = (d i).2 from hd i trivial).symm
  rw [max_eq_left h]
  exact (show code (c i).1 (z i) = (c i).2 from hz.1 i trivial).trans
    (show code (c i).1 (y i) = (c i).2 from hc i trivial).symm

theorem box_ext {μ ν : Measure (J → Input)} [IsFiniteMeasure μ]
    (h : ∀ c, μ (rectangle c) = ν (rectangle c)) : μ = ν := by
  have : Nonempty (J → Cell) := ⟨fun _ => slot 0 (0,fun _ => false)⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (J → Cell)
  apply Measure.ext_of_generateFrom_of_iUnion (boxes J) (fun n => rectangle (f n))
    (boxes_generate J) (boxes_pi J) _ (fun n => ⟨_,rfl⟩) (fun _ => measure_ne_top _ _)
  · rintro _ ⟨c,rfl⟩
    exact h c
  apply eq_univ_of_forall
  intro y
  obtain ⟨n,e⟩ := hf (fun i => slot 0 (y i))
  exact mem_iUnion.mpr ⟨n,by rw [e]; exact fun _ _ => rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
