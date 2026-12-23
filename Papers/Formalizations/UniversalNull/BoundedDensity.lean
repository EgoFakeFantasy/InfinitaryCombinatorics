import Formalizations.UniversalNull.RandomIntegrals
import Formalizations.UniversalNull.RekeyDensity

/-! The bounded-name version of the Radon–Nikodym identity.
The appended input may be reindexed by an arbitrary nonsingular map. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasureTheory
open scoped NNReal

variable {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

def MassOp.along (i : BoundedLatticeHom A B) : MassOp (Point A) (Point B) :=
  MassOp.pull (continuous_pull i).measurable

open MassOp in
theorem MassOp.along_bit (i : BoundedLatticeHom A B) (a : A) :
    (along i).run (bit (traceSet a)) = bit (traceSet (i a)) := by
  funext y
  by_cases h : y (i a)
  · exact (indicator_of_mem (show stonePull i y ∈ traceSet a from h) (fun _ => (1 : ℝ≥0∞))).trans
      (indicator_of_mem (show y ∈ traceSet (i a) from h) (fun _ => (1 : ℝ≥0∞))).symm
  exact (indicator_of_notMem (show stonePull i y ∉ traceSet a from h) (fun _ => (1 : ℝ≥0∞))).trans
    (indicator_of_notMem (show y ∉ traceSet (i a) from h) (fun _ => (1 : ℝ≥0∞))).symm

namespace RandomColumn
open MassOp
variable {M W C : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra C]
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω} {γ : Measure Γ}
    {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)
    [IsProbabilityMeasure γ] [MeasurableSpace.CountablyGenerated Γ]
    (e : W ≃o Rand γ M) (P : Law γ M)
    {p : Point M → A → ℝ≥0∞} (I : NameIntegral p) (Q : Law γ A) (U : Reading (down e))

theorem derivative_le (b : Rand μ A) (x : Point M) :
    ∀ᵐ w ∂γ, derivative mk hk I Q b (x,w) ≤ 1 := by
  let H := mix_marginal I Q
  let v := rekeyInput mk hk A b
  filter_upwards [H.normalized x,H.add v vᶜ inf_compl_eq_bot x] with w h l
  rw [sup_compl_eq_top,h] at l
  exact le_self_add.trans_eq l.symm

theorem restrict_next (b : Rand μ A) {J : Set Γ} (mJ : MeasurableSet J) :
    (restrictOp e P J).run (fun x => nextName mk hk e I Q U x b) =
      fun x => I.op x (fun y => Q.p y (rekeyInput mk hk A b ⊓ test γ A J)) := by
  obtain ⟨V⟩ := reading_exists (truthInv M)
  let F := derivative mk hk I Q b
  let T := fun t => min (F t) 1
  have mt : Measurable T := (derivative_meas mk hk I Q b).min measurable_const
  have eq (x : Point M) : ∀ᵐ w ∂γ, F (x,w) = T (x,w) :=
    (derivative_le mk hk I Q b x).mono fun _ h => (min_eq_left h).symm
  have eq' : F =ᶠ[order γ M] T := eventually_curry_iff.mpr (Eventually.of_forall eq)
  change (restrictOp e P J).run (U.value F) = _
  rw [U.congr eq',restrict_reading e P U V mJ mt ENNReal.one_ne_top (fun _ => min_le_right _ _)]
  apply V.represent (I.cont _)
  apply Eventually.of_forall
  intro x
  exact (rn_identity mk hk I Q x b mJ).symm.trans
    (lintegral_congr_ae (ae_restrict_of_ae (eq x)))

variable (d : B ≃o Rand μ A) (c : C ≃o Rand γ A)
    {q : Point W → B → ℝ≥0∞} (K : NameIntegral q)
    (agree : ∀ b, ∀ᶠ x in residual (Point W), q x b = nextName mk hk e I Q U x (d b))

def reindexed : BoundedLatticeHom B C :=
  (down c).comp ((rekeyInput mk hk A).comp (show BoundedLatticeHom B (Rand μ A) from d))

include agree in
theorem rn_bounded {J : Set Γ} (mJ : MeasurableSet J)
    {F : Point B → ℝ≥0∞} (cf : Continuous F) {b : ℝ≥0∞} (nb : b ≠ ∞)
    (bd : ∀ x, F x ≤ b) :
    (restrictOp e P J).run (K.massOp.run F) =
      I.massOp.run ((restrictOp c Q J).run ((along (reindexed mk hk d c)).run F)) := by
  apply ((restrictOp e P J).comp K.massOp).stone
    (I.massOp.comp ((restrictOp c Q J).comp (along (reindexed mk hk d c)))) _ cf nb bd
  intro v
  have val : K.massOp.run (bit (traceSet v)) =
      fun x => nextName mk hk e I Q U x (d v) :=
    equal_continuous (K.cont _) (U.continuous _) (by
      filter_upwards [K.read v,agree v] with x h hx
      exact h.trans hx)
  change (restrictOp e P J).run (K.massOp.run (bit (traceSet v))) =
    I.massOp.run ((restrictOp c Q J).run ((along (reindexed mk hk d c)).run (bit (traceSet v))))
  rw [val,restrict_next mk hk e P I Q U _ mJ,along_bit,restrict_trace]
  have ev : c (reindexed mk hk d c v) = rekeyInput mk hk A (d v) := c.apply_symm_apply _
  simp only [ev,inf_comm (test γ A J)]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
