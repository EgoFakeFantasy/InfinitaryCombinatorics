import Formalizations.UniversalNull.SamplerArrow
import Formalizations.UniversalNull.StepIdentities

/-! One state, its actual support, and a common integral are transported
together. This also records the old values for maps of samplers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace
variable {Ω Γ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Γ] [CountablyGenerated Δ]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure Γ} [IsProbabilityMeasure γ]
    {δ : Measure Δ} [IsProbabilityMeasure δ]

open MassOp KeyFiltration DiagonalDensity
variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    (D : StateName A M)

def StateName.overBase (j : CompleteLatticeHom M N) : StateName A N where
  supp := j ∘ D.supp
  val x := D.val (stonePull j.toBoundedLatticeHom x)
  strict := ⟨fun _ => D.strict.charge _,
    fun v => readable_pull _ _ (Relative.proj_gc j) (D.strict.read v),
    fun v => (residual_pull _ _ (Relative.proj_gc j)).eventually (D.strict.support v)⟩
  op := {
    op := fun x => D.op.op (stonePull j.toBoundedLatticeHom x)
    unit := fun _ => D.op.unit _
    hom := fun _ => D.op.hom _
    read := fun v => (residual_pull _ _ (Relative.proj_gc j)).eventually (D.op.read v)
    cont := fun f => (D.op.cont f).comp (continuous_pull _) }

theorem StateName.over_coherent (j : CompleteLatticeHom M N) :
    Coherent (CompleteLatticeHom.id A) j D.val (D.overBase j).val :=
  fun _ => Eventually.of_forall fun _ => rfl

def StateName.next {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)
    (v : Extension μ A) :=
  nextSupport mk hk (present γ M) D.op (distribution γ A) (present μ A v)

structure StateName.Lifted {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)
    (K : StateName (Extension μ A) (Extension γ M)) : Prop where
  supp : ∀ v, K.supp v = D.next mk hk v
  law : LiftLaw D.op K.op (changeInput mk hk A)
  old : Coherent (extend μ A) (extend γ M) D.val K.val

theorem StateName.lifted {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ) :
    ∃ K, D.Lifted mk hk K := by
  obtain ⟨V⟩ := reading_exists (down (present γ M))
  obtain ⟨K,law,strict⟩ := lift_law D.op mk hk D.strict V
  obtain ⟨_,_,old⟩ := rekey_state mk hk (present γ M) D.op (distribution γ A) V
    (distribution γ M) D.strict
  exact ⟨⟨_,_,strict,K⟩,fun _ => rfl,law,old⟩

variable (η : Measure Γ) [IsProbabilityMeasure η]

def StateName.raise : StateName (Extension η A) (Extension η M) :=
  (D.lifted measurable_id (QuasiMeasurePreserving.id η)).choose

theorem StateName.raise_spec :
    D.Lifted measurable_id (QuasiMeasurePreserving.id η) (D.raise η) :=
  (D.lifted measurable_id (QuasiMeasurePreserving.id η)).choose_spec

theorem StateName.raise_hit (s : Motion Move Γ η) (α : Dynamics A)
    (hit : ∀ x, x ≠ ⊥ → ∃ g, D.supp (α.map g x) ≠ ⊥)
    (v : Extension η A) (nv : v ≠ ⊥) :
    ∃ g, (D.raise η).supp ((α.append s).map g v) ≠ ⊥ := by
  obtain ⟨g,h⟩ := reverse_step (present η M) D.op (distribution η A) s α.map
    D.strict hit (present η A v) nv
  refine ⟨g,?_⟩
  rw [(D.raise_spec η).supp,StateName.next,nextSupport]
  have e : rekeyInput measurable_id (QuasiMeasurePreserving.id η) A
      (present η A ((α.append s).map g v)) = present η A ((α.append s).map g v) :=
    congrArg (present _ A) (change_id _)
  rw [e]
  exact h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
