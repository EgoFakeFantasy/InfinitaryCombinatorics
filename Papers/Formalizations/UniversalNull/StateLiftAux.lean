import Formalizations.UniversalNull.LiftedState
import Formalizations.UniversalNull.SplitExchange

/-! Support and identities of common-input extensions. The codomain can
be changed by a complete embedding after constructing the state. -/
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

variable (η : Measure Γ) [IsProbabilityMeasure η]

theorem StateName.over_mass (j : CompleteLatticeHom M N) {J : Set Ω} (m : MeasurableSet J)
    (v : Extension μ M) (f : Point A → ℝ≥0∞)
    (e : D.op.massOp.run f = massAt μ J v) :
    (D.overBase j).op.massOp.run f = massAt μ J (rebase μ j v) := by
  change (along j.toBoundedLatticeHom).run (D.op.massOp.run f) = _
  rw [e]
  exact (integrate_rebase μ M j m v).symm

theorem raise_support (v : Extension η A) (nv : v ≠ ⊥) :
    ∃ t, t ≠ ⊥ ∧ ∀ {M : Type u} [CompleteBooleanAlgebra M] (F : StateName A M),
      F.supp t ≠ ⊥ → (F.raise η).supp v ≠ ⊥ := by
  let P := distribution η A
  obtain ⟨E,m,e⟩ := event_rep _ (present η A v)
  have off : event (order η A) E m ⊓ test η A univ ≠ ⊥ := by
    rw [e,test_eq _ _ MeasurableSet.univ]
    change present η A v ⊓ ⊤ ≠ ⊥
    rw [inf_top_eq]
    exact nv
  obtain ⟨t,nt,ε,pos,lb⟩ := event_piece P m MeasurableSet.univ off
  refine ⟨t,nt,?_⟩
  intro M _ F ne
  rw [(F.raise_spec η).supp,StateName.next,← e]
  have ac : η.restrict univ ≪ η.map id := by
    rw [Measure.restrict_univ,Measure.map_id]
  exact rekey_positive measurable_id (QuasiMeasurePreserving.id η) _ F.op P F.strict
    m univ ac ne pos lb

def Over.raise {i : CompleteLatticeHom M A} (q : Over i) : Over (rebase η i) :=
  ⟨_,(rebase_state η i q.property).choose_spec.1⟩

theorem Over.raise_coherent {i : CompleteLatticeHom M A} (q : Over i) :
    Coherent (extend η A) (extend η M) q.val (Over.raise η q).val :=
  (rebase_state η i q.property).choose_spec.2

variable {i : CompleteLatticeHom M A}
theorem StateName.exchange_old (γ : Measure Ω) [IsProbabilityMeasure γ]
    (D : StateName A (Extension γ M)) :
    Coherent (extend η A) (rebase γ (extend η M)) D.val
      ((D.raise η).overBase (asComplete (exchange γ η M))).val := by
  have h := (D.raise_spec η).old.trans ((D.raise η).over_coherent (asComplete (exchange γ η M)))
  have e : (asComplete (exchange γ η M)).comp (extend η _) = rebase γ (extend η M) :=
    CompleteLatticeHom.ext (exchange_first η)
  rw [e] at h
  exact h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
