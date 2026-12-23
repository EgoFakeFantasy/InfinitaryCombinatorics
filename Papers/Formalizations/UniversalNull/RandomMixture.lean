import Formalizations.UniversalNull.RandomLaw
import Formalizations.UniversalNull.MovingKernel

/-! Integrate the upper random step over the old quotient state.
All constant input tests are built from a single probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {i : CompleteLatticeHom M A} {p : Point M → A → ℝ≥0∞}
    (I : NameIntegral p) (Q : Law μ A)

def mix (x : Point M) (b : Rand μ A) : ℝ≥0∞ :=
  I.op x (fun y => Q.p y b)

omit [IsProbabilityMeasure μ] in
theorem mix_charge (x : Point M) : Charge (mix I Q x) :=
  average_charge (I.op x) (I.unit x) Q.p Q.strict.charge

theorem mix_strict (h : StrictName (project i) p) :
    StrictName (fun b => project i (Q.proj b)) (mix I Q) := by
  refine ⟨mix_charge I Q,fun b => ⟨_,(I.cont _).measurable,EventuallyEq.rfl⟩,fun b => ?_⟩
  exact I.support h (Q.cont b) (fun y => ((Q.strict.charge y).mono le_top).trans_eq
    (Q.strict.charge y).2.1) (Q.strict.support b)

theorem mix_marginal : JointMarginal (mix I Q) (test μ A) μ := by
  refine ⟨fun x => ⟨mix_charge I Q x,?_,?_,?_,?_,?_⟩,fun b => (I.cont _).measurable⟩
  · rw [test_eq _ _ MeasurableSet.empty]
    rfl
  · intro J K mJ mK sub
    rw [test_eq _ _ mJ,test_eq _ _ mK]
    exact (event_le _).mpr (Eventually.of_forall fun _ h => sub h)
  · intro J K mJ mK _
    rw [test_eq _ _ (mJ.union mK),test_eq _ _ mJ,test_eq _ _ mK]
    rfl
  · intro J K mJ mK dis
    rw [test_eq _ _ mJ,test_eq _ _ mK,disjoint_iff]
    apply bot_unique
    exact (event_le _ (hs := (measurable_snd mJ).inter (measurable_snd mK))
      (ht := MeasurableSet.empty)).mpr
        (Eventually.of_forall fun _ h => (Set.disjoint_left.mp dis h.1 h.2).elim)
  intro J mJ
  exact average_constant (I.op x) (I.unit x) (Q.test_mass mJ)

theorem mix_pull (P : Law μ M) (h : StrictName (project i) p)
    (x : Point M) (b : Rand μ M) : mix I Q x (lift μ i b) = P.p x b := by
  unfold mix
  rw [P.natural Q i b]
  exact I.eval h _ (P.cont b)
    (fun z => ((P.strict.charge z).mono le_top).trans_eq (P.strict.charge z).2.1) x

theorem mix_old (a : A) {J : Set Ω} (mJ : MeasurableSet J) :
    ∀ᶠ x in residual (Point M),
      mix I Q x (base μ A a ⊓ test μ A J) = p x a * μ J := by
  filter_upwards [I.read a] with x hx
  unfold mix
  rw [Q.old a mJ,I.hom _ _ (measure_ne_top _ _),hx,mul_comm]

theorem mix_test (P : Law μ M) (h : StrictName (project i) p)
    (E : Set (Point M × Ω)) (me : MeasurableSet E) {J : Set Ω} (mJ : MeasurableSet J) :
    ∀ᶠ x in residual (Point M),
      mix I Q x (lift μ i (event _ E me) ⊓ test μ A J) = μ (J ∩ fibre E x) := by
  filter_upwards [P.mass _ (me.inter (measurable_snd mJ))] with x hx
  rw [← lift_test μ i mJ,← InfHomClass.map_inf,mix_pull I Q P h,test_eq _ _ mJ,inter_comm]
  exact hx

variable [MeasurableSpace.CountablyGenerated Ω]

theorem mix_moving (P : Law μ M) (h : StrictName (project i) p)
    (b : Rand μ A) (E : Set (Point M × Ω)) (me : MeasurableSet E) :
    ∀ᶠ x in residual (Point M),
      ∫⁻ w in fibre E x, (mix_marginal I Q).density b (x,w) ∂μ =
        mix I Q x (b ⊓ lift μ i (event _ E me)) :=
  (mix_marginal I Q).moving b _ _ (fun _ => me.preimage measurable_prodMk_left)
    (fun _ mJ => mix_test I Q P h E me mJ)

theorem mix_constant {r : A → M} (h : StrictName r p) (a : A) :
    ∀ᶠ x in residual (Point M), ∀ᵐ w ∂μ,
      (mix_marginal I Q).density (base μ A a) (x,w) = p x a :=
  (mix_marginal I Q).constant _ _ (fun x =>
    (((h.charge x).mono le_top).trans_lt (by rw [(h.charge x).2.1]; exact ENNReal.one_lt_top)).ne)
    (fun _ mJ => mix_old I Q a mJ)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
