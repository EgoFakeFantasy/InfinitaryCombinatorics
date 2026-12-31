import Formalizations.UniversalNull.RowIdentity
import Formalizations.UniversalNull.SampleInjections

/-! Reinterpret an actual joint input in two steps. On the second
block this is recomputation over a larger base for every old event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

open KeyFiltration
variable {Γ Ω : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [CountablyGenerated Γ] [CountablyGenerated Ω] (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Type u) [CompleteBooleanAlgebra M]

def dropFirst : Coupled (pairBase γ M) → Point M
  | .left x => stonePull (extend γ M).toBoundedLatticeHom x
  | .right y => y.1

theorem drop_meas : Measurable (dropFirst γ M) := by
  intro S m
  let j := extend γ M
  refine ⟨(continuous_pull j.toBoundedLatticeHom).measurable m,measurable_fst m,?_⟩
  change present γ M (truthInv _ (event _ _
      ((continuous_pull j.toBoundedLatticeHom).measurable m))) =
    event _ _ (measurable_fst m)
  rw [pull_trace j m]
  have eq : stoneTruth M (truthInv M (event _ S m)) = event _ S m :=
    (stoneTruth M).apply_symm_apply _
  exact congrArg (pull Prod.fst measurable_fst (L := order γ M) (K := residual (Point M)) (by
    apply tendsto_def.mpr
    intro D h
    exact eventually_curry_iff.mpr ((show ∀ᶠ x in residual (Point M), x ∈ D from h).mono
      fun _ hx => Eventually.of_forall fun _ => hx))) eq

theorem flatten_extra (a : Extension μ M) {S} {m : MeasurableSet S}
    (ha : present μ M a = event _ S m) :
    present (γ.prod μ) M (flatten γ μ M (rebase μ (extend γ M) a)) =
      event _ ((fun z : Point M × Γ × Ω => (z.1,z.2.2)) ⁻¹' S)
        ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) m) := by
  apply (associate (residual (Point M)) γ μ).injective
  rw [flatten_eq,rebase_eq,ha,lift_eq]
  exact Coupled.step_read (pairBase γ M) μ (((drop_meas γ M).prodMap
    (measurable_id (α := Ω))) m)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (I J : Type) [Fintype I] [Fintype J]

def splitTuple : CompleteLatticeHom (Extension (inputs b a (I ⊕ J)) M)
    (Extension (inputs b a J) (Extension (inputs b a I) M)) :=
  (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (flatten (inputs b a I) (inputs b a J) M).symm).comp
    (changeInput (joinInputs I J).measurable
      (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving M)

theorem split_eq (v : Extension (inputs b a (I ⊕ J)) M) :
    present _ M (flatten (inputs b a I) (inputs b a J) M (splitTuple M b a I J v)) =
      rekeyInput (joinInputs I J).measurable
        (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving M (present _ M v) := by
  let u := flatten (inputs b a I) (inputs b a J) M
  let k := changeInput (joinInputs I J).measurable
    (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving M
  exact congrArg (present _ M) (u.apply_symm_apply (k v))

theorem split_prefix (v : Extension (inputs b a I) M) :
    splitTuple M b a I J (pickInputs b a (inLeft I J) M v) = extend (inputs b a J) _ v := by
  apply (flatten (inputs b a I) (inputs b a J) M).injective
  apply (present _ M).injective
  obtain ⟨S,m,h⟩ := event_rep _ (present (inputs b a I) M v)
  rw [flatten_first _ _ _ v h.symm]
  unfold pickInputs
  rw [split_eq,changeInput_eq,← h,rekey_eq,rekey_eq]
  rfl

theorem split_extra (v : Extension (inputs b a J) M) :
    splitTuple M b a I J (pickInputs b a (inRight I J) M v) =
      rebase (inputs b a J) (extend (inputs b a I) M) v := by
  apply (flatten (inputs b a I) (inputs b a J) M).injective
  apply (present _ M).injective
  obtain ⟨S,m,h⟩ := event_rep _ (present (inputs b a J) M v)
  rw [flatten_extra _ _ _ v h.symm]
  unfold pickInputs
  rw [split_eq,changeInput_eq,← h,rekey_eq,rekey_eq]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
