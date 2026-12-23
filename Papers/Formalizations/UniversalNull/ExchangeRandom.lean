import Formalizations.UniversalNull.CompleteRekey
import Formalizations.UniversalNull.FlattenIntegrals
import Formalizations.UniversalNull.FlattenNaturality

/-! Interchange of two full inputs, including box integrals and
naturality on the complete algebras. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {Γ Ω : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [CountablyGenerated Γ] [CountablyGenerated Ω] (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Type u) [CompleteBooleanAlgebra M]

omit [CountablyGenerated Γ] [CountablyGenerated Ω] in
theorem swap_ns : QuasiMeasurePreserving Prod.swap (γ.prod μ) (μ.prod γ) :=
  Measure.measurePreserving_swap.quasiMeasurePreserving

def transpose : CompleteLatticeHom (Extension (γ.prod μ) M) (Extension (μ.prod γ) M) :=
  changeInput measurable_swap (swap_ns μ γ) M

theorem transpose_twice (v : Extension (γ.prod μ) M) :
    transpose μ γ M (transpose γ μ M v) = v := by
  apply (present _ _).injective
  unfold transpose
  rw [changeInput_eq,changeInput_eq]
  obtain ⟨E,m,h⟩ := event_rep _ (present (γ.prod μ) M v)
  rw [← h,rekey_eq,rekey_eq]
  rfl

def swapInputs : Extension (γ.prod μ) M ≃o Extension (μ.prod γ) M where
  toFun := transpose γ μ M
  invFun := transpose μ γ M
  left_inv := transpose_twice γ μ M
  right_inv := transpose_twice μ γ M
  map_rel_iff' := by
    intro a b
    change transpose γ μ M a ≤ transpose γ μ M b ↔ a ≤ b
    exact ⟨fun h => by
      have le := OrderHomClass.mono (transpose μ γ M) h
      rwa [transpose_twice,transpose_twice] at le,fun h => OrderHomClass.mono (transpose γ μ M) h⟩

def exchange : Extension μ (Extension γ M) ≃o Extension γ (Extension μ M) :=
  (flatten γ μ M).trans ((swapInputs γ μ M).trans (flatten μ γ M).symm)

theorem transpose_trace {J : Set Γ} (mJ : MeasurableSet J) {H : Set Ω} (mH : MeasurableSet H)
    (v : Extension (γ.prod μ) M) :
    (integrate (μ.prod γ) M (H ×ˢ J)).run (bit (traceSet (transpose γ μ M v))) =
      (integrate (γ.prod μ) M (J ×ˢ H)).run (bit (traceSet v)) := by
  rw [integrate_trace,integrate_trace]
  let P := distribution (μ.prod γ) M
  let Q := distribution (γ.prod μ) M
  apply equal_continuous (P.cont _) (Q.cont _)
  unfold transpose
  rw [changeInput_eq]
  obtain ⟨E,m,eq⟩ := event_rep _ (present (γ.prod μ) M v)
  rw [← eq]
  filter_upwards [rn_section measurable_swap (swap_ns μ γ) P m (mH.prod mJ),
    Q.mass _ ((measurable_snd (mJ.prod mH)).inter m)] with y h k
  rw [test_eq _ _ (mJ.prod mH),inf_comm _ (rekeyInput _ _ _ _)]
  refine h.trans (Eq.trans ?_ k.symm)
  have e := Measure.map_apply (μ := μ.prod γ) measurable_swap
    ((mJ.prod mH).inter (show MeasurableSet (fibre E y) from measurable_prodMk_left m))
  rw [Measure.prod_swap] at e
  apply Eq.trans _ e.symm
  congr 1
  ext w
  change ((w.1 ∈ H ∧ w.2 ∈ J) ∧ (y,w.swap) ∈ E) ↔ ((w.2 ∈ J ∧ w.1 ∈ H) ∧ (y,w.swap) ∈ E)
  tauto

theorem exchange_trace {J : Set Γ} (mJ : MeasurableSet J) {H : Set Ω} (mH : MeasurableSet H)
    (v : Extension μ (Extension γ M)) :
    (integrate μ M H).run ((integrate γ (Extension μ M) J).run (bit (traceSet (exchange γ μ M v)))) =
      (integrate γ M J).run ((integrate μ (Extension γ M) H).run (bit (traceSet v))) := by
  rw [flatten_trace μ γ M mH mJ,flatten_trace γ μ M mJ mH]
  unfold exchange
  rw [OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply]
  exact transpose_trace γ μ M mJ mH _

variable {A : Type u} [CompleteBooleanAlgebra A]

theorem exchange_natural (i : CompleteLatticeHom M A) (v : Extension μ (Extension γ M)) :
    exchange γ μ A (rebase μ (rebase γ i) v) =
      rebase γ (rebase μ i) (exchange γ μ M v) := by
  apply (flatten μ γ A).injective
  rw [flatten_natural μ γ i]
  unfold exchange
  simp only [OrderIso.trans_apply,OrderIso.apply_symm_apply,flatten_natural]
  exact changeInput_rebase measurable_swap (swap_ns μ γ) i _

theorem integrate_rebase (i : CompleteLatticeHom M A) {J : Set Γ} (mJ : MeasurableSet J)
    (v : Extension γ M) :
    (integrate γ A J).run (bit (traceSet (rebase γ i v))) =
      (along i.toBoundedLatticeHom).run ((integrate γ M J).run (bit (traceSet v))) := by
  rw [integrate_trace,integrate_trace,rebase_eq]
  have eq := (distribution γ M).natural (distribution γ A) i (test γ M J ⊓ present γ M v)
  rw [InfHomClass.map_inf,lift_test _ _ mJ] at eq
  exact eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
