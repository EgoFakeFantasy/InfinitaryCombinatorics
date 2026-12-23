import Formalizations.UniversalNull.ExchangeRandom
import Formalizations.UniversalNull.RestrictUnique

/-! A uniform extension of the two state identities. The state is chosen
before the extra inputs, test regions or joint events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {S M A : Type u} [CompleteBooleanAlgebra S] [CompleteBooleanAlgebra M]
    [CompleteBooleanAlgebra A]
    {Γ Ω Δ Λ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [MeasurableSpace Δ] [MeasurableSpace Λ]
    [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ] [CountablyGenerated Λ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ} {ν : Measure Λ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure δ] [IsProbabilityMeasure ν]
    {p : Point M → A → ℝ≥0∞} {r : A → M} (I : NameIntegral p)

abbrev massAt (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Set Ω) (v : Extension μ A) :=
  (integrate μ A H).run (bit (traceSet v))

theorem mass_bound (H : Set Ω) (v : Extension μ A) : ∀ y, massAt μ H v y ≤ 1 := by
  unfold massAt
  rw [integrate_trace]
  intro y
  have c := (distribution μ A).strict.charge y
  exact (c.mono le_top).trans_eq c.2.1

def LiftLaw {q : Point (Extension γ M) → Extension δ A → ℝ≥0∞}
    (K : NameIntegral q) (h : CompleteLatticeHom (Extension δ A) (Extension γ A)) : Prop :=
  ∀ J, MeasurableSet J → ∀ F : Point (Extension δ A) → ℝ≥0∞, Continuous F →
    (∀ y, F y ≤ 1) →
    (integrate γ M J).run (K.massOp.run F) =
      I.massOp.run ((integrate γ A J).run ((along h.toBoundedLatticeHom).run F))

theorem lift_law {k : Γ → Δ} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ δ)
    (h : StrictName r p) (U : Reading (down (present γ M))) :
    ∃ K : NameIntegral (fun x v => nextName mk hk (present γ M) I (distribution γ A)
        U x (present δ A v)),
      LiftLaw I K (changeInput mk hk A) ∧
      StrictName (fun v => nextSupport mk hk (present γ M) I (distribution γ A) (present δ A v))
        (fun x v => nextName mk hk (present γ M) I (distribution γ A) U x (present δ A v)) := by
  obtain ⟨n,_,_⟩ := rekey_state mk hk (present γ M) I (distribution γ A) U (distribution γ M) h
  have g : StrictName (fun v => nextSupport mk hk (present γ M) I (distribution γ A) (present δ A v))
      (fun x v => nextName mk hk (present γ M) I (distribution γ A) U x (present δ A v)) :=
    ⟨fun x => (n.charge x).pull (show BoundedLatticeHom (Extension δ A) (Rand δ A) from
      present δ A),fun v => n.read _,fun v => n.support _⟩
  obtain ⟨K⟩ := g.integral
  exact ⟨K,fun _ m _ c b =>
    rn_bounded mk hk (present γ M) (distribution γ M) I (distribution γ A) U
      (present δ A) (present γ A) K (fun _ => EventuallyEq.rfl) m c ENNReal.one_ne_top b,g⟩

theorem tests_bounded (i : CompleteLatticeHom S (Extension μ A))
    (j : CompleteLatticeHom S (Extension ν M)) (H : Set Ω) (T : Set Λ)
    (old : ∀ v, I.massOp.run (massAt μ H (i v)) = massAt ν T (j v))
    {f : Point S → ℝ≥0∞} (cf : Continuous f) (bd : ∀ y, f y ≤ 1) :
    I.massOp.run ((integrate μ A H).run ((along i.toBoundedLatticeHom).run f)) =
      (integrate ν M T).run ((along j.toBoundedLatticeHom).run f) := by
  apply (I.massOp.comp ((integrate μ A H).comp (along i.toBoundedLatticeHom))).stone
    ((integrate ν M T).comp (along j.toBoundedLatticeHom)) _ cf ENNReal.one_ne_top bd
  intro t
  simp only [MassOp.comp,along_bit]
  exact old t

variable {q : Point (Extension γ M) → Extension δ A → ℝ≥0∞} (K : NameIntegral q)
    {h : CompleteLatticeHom (Extension δ A) (Extension γ A)}

theorem LiftLaw.transfer (step : LiftLaw I K h)
    {H : Set Ω} (mH : MeasurableSet H) (T : Set Λ)
    (v : Extension μ (Extension δ A)) (w : Extension ν (Extension γ M))
    (old : ∀ J, MeasurableSet J →
      I.massOp.run ((integrate γ A J).run (massAt μ H (rebase μ h v))) =
        (integrate γ M J).run (massAt ν T w)) :
    K.massOp.run (massAt μ H v) = massAt ν T w := by
  refine restrict_unique (present γ M) (distribution γ M) (K.cont _) (integrate_cont _ _ _ _)
    ENNReal.one_ne_top ((K.massOp.mono (g := fun _ => 1) (mass_bound H v)).trans (K.massOp.const 1)) (mass_bound T w) ?_
  · intro J mJ
    refine (step J mJ _ (integrate_cont _ _ _ _) (mass_bound H v)).trans ?_
    change I.massOp.run ((integrate γ A J).run ((along h.toBoundedLatticeHom).run
      (massAt μ H v))) = (integrate γ M J).run (massAt ν T w)
    unfold massAt
    rw [← integrate_rebase _ _ h mH v]
    exact old J mJ

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
