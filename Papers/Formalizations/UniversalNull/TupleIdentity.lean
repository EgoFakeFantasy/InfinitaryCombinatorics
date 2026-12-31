import Formalizations.UniversalNull.GroveReverse
import Formalizations.UniversalNull.RowIdentity
import Formalizations.UniversalNull.TupleAmalgam

/-! Extension from finite clopen tuple tests to arbitrary joint events
of the completed relative power. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

variable {I J K : Type}

variable [Fintype I] [Fintype J]



open MeasurableSpace MassOp
variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [CountablyGenerated Ω] [CountablyGenerated Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


theorem FibreRow.meet (p q : FibreRow R T I) :
    ∃ r : FibreRow R T I, p.val f ⊓ q.val f = r.val f := by
  refine ⟨⟨p.root ⊓ q.root,fun i => ⟨_,(p.slot i).property.inter (q.slot i).property⟩⟩,?_⟩
  rw [FibreRow.val,FibreRow.val,FibreRow.val,← region_inter]
  apply region_eq
  ext z
  simp only [FibreRow.block,FibreRow.holds,mem_inter_iff,mem_setOf_eq,
    InfHomClass.map_inf,inf_Prop_eq,forall_and]
  tauto

theorem tuple_identity {p : Point M → Y → ℝ≥0∞} (D : NameIntegral p)
    (i : BoundedLatticeHom (TupleBA f (I ⊕ J)) (Extension μ Y))
    (j : CompleteLatticeHom (TupleBA f (I ⊕ J)) (Extension ν M))
    (H : Set Ω) {L : Set Λ} (mL : MeasurableSet L)
    (old : ∀ (p : FibreRow R T I) (q : FibreRow R T J),
      D.massOp.run (massAt μ H (i ((p.concat q).val f))) =
        massAt ν L (j ((p.concat q).val f))) (x : TupleBA f (I ⊕ J)) :
    D.massOp.run (massAt μ H (i x)) = massAt ν L (j x) := by
  let B := {z : TupleBA f (I ⊕ J) | z = ⊥ ∨ ∃ q : FibreRow R T (I ⊕ J), z = q.val f}
  refine dense_identity D i j H mL B (Or.inl rfl) ?_ ?_ ?_ ?_ x
  · exact Or.inr ⟨baseRow _ ⊤,by rw [baseRow_val,TopHomClass.map_top]⟩
  · rintro _ (rfl|⟨q,rfl⟩) _ (rfl|⟨w,rfl⟩)
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (inf_bot_eq _)
    exact Or.inr (q.meet f w)
  · intro v n
    obtain ⟨U,h,⟨z,hz⟩,rfl⟩ := region_dense v n
    obtain ⟨q,k,l⟩ := h z hz
    exact ⟨q.val f,Or.inr ⟨q,rfl⟩,(region_ne _).mpr ⟨_,k⟩,region_mono _ _ l⟩
  rintro _ (rfl|⟨q,rfl⟩)
  · rw [BotHomClass.map_bot,BotHomClass.map_bot,mass_zero,mass_zero]
    exact funext fun x => D.unit x 0
  obtain ⟨p,t,rfl⟩ := tuple_split q
  exact old p t

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
