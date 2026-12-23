import Formalizations.UniversalNull.RandomLaw

/-! Change the law of a full random input along a nonsingular map.
An old mass bound on a retained region gives a uniform new bound. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω} {γ : Measure Γ}
    {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)

def rekeyInput (A : Type*) [CompleteBooleanAlgebra A] :
    BoundedLatticeHom (Rand μ A) (Rand γ A) :=
  pull (fun x => (x.1,k x.2)) (measurable_fst.prodMk (mk.comp measurable_snd)) (by
    apply tendsto_def.mpr
    intro E h
    exact eventually_curry_iff.mpr ((eventually_curry_iff.mp h).mono fun _ l => hk.ae l))

theorem rekey_eq (E : Set (Point A × Ω)) (me : MeasurableSet E) :
    rekeyInput mk hk A (event _ E me) =
      event _ ((fun x => (x.1,k x.2)) ⁻¹' E)
        ((measurable_fst.prodMk (mk.comp measurable_snd)) me) := rfl

theorem rekey_base (a : A) : rekeyInput mk hk A (base μ A a) = base γ A a := rfl

theorem uniform_bound {ξ ν : Measure Ω} [IsFiniteMeasure ξ] [IsFiniteMeasure ν]
    (ac : ξ ≪ ν) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ∀ S, MeasurableSet S → r ≤ ξ S → d ≤ ν S := by
  have fin : ∫⁻ x, ξ.rnDeriv ν x ∂ν ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv ac]
    exact measure_ne_top _ _
  obtain ⟨δ,hδ,bound⟩ := exists_pos_setLIntegral_lt_of_measure_lt fin hr.ne'
  obtain ⟨d,hd,lt⟩ := exists_between hδ
  refine ⟨d,hd,ne_top_of_lt lt,fun S m h => ?_⟩
  by_contra! no
  exact (bound S (no.trans lt)).not_ge (h.trans_eq (Measure.setLIntegral_rnDeriv' ac m).symm)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem transport_lower (Q : Law γ A)
    {E : Set (Point A × Ω)} (m : MeasurableSet E) (J : Set Ω)
    (ac : μ.restrict J ≪ γ.map k) (a : A) {r : ℝ≥0∞} (hr : 0 < r)
    (old : ∀ᶠ y in residual (Point A), y a → r ≤ μ (fibre E y ∩ J)) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      ∀ y : Point A, y a → d ≤ Q.p y (rekeyInput mk hk A (event _ E m)) := by
  obtain ⟨d,hd,fin,lb⟩ := uniform_bound ac hr
  let b := rekeyInput mk hk A (event _ E m)
  have lo : ∀ᶠ y in residual (Point A), y a → d ≤ Q.p y b := by
    filter_upwards [old,Q.mass _ ((measurable_fst.prodMk (mk.comp measurable_snd)) m)] with y h hy
    intro ya
    have mf : MeasurableSet (fibre E y) := m.preimage measurable_prodMk_left
    have u := lb (fibre E y) mf (by rw [Measure.restrict_apply mf]; exact h ya)
    rw [Measure.map_apply mk mf] at u
    exact u.trans_eq hy.symm
  refine ⟨d,hd,fin,fun y ya => ?_⟩
  by_contra! no
  have op : IsOpen {z | Q.p z b < d} := isOpen_lt (Q.cont b) continuous_const
  obtain ⟨z,⟨hz,lt⟩,l⟩ := (dense_of_mem_residual lo).inter_open_nonempty _
    ((trace_open a).inter op) ⟨y,ya,no⟩
  exact (l hz).not_gt lt

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
