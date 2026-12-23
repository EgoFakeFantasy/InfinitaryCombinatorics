import Formalizations.UniversalNull.RekeyInput
import Formalizations.UniversalNull.RandomStateLift

/-! The reindexed state and its joint reading. The old support need
not be a projection or a homomorphism. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω} {γ : Measure Γ}
    {k : Γ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ μ)


variable [IsProbabilityMeasure γ] [MeasurableSpace.CountablyGenerated Γ]
    {W : Type*} [CompleteBooleanAlgebra W] (e : W ≃o Rand γ M)
    {p : Point M → A → ℝ≥0∞} {r : A → M}
    (I : NameIntegral p) (Q : Law γ A) (U : Reading (down e))

def derivative (b : Rand μ A) : Point M × Γ → ℝ≥0∞ :=
  (mix_marginal I Q).density (rekeyInput mk hk A b)

def nextName (x : Point W) (b : Rand μ A) : ℝ≥0∞ :=
  U.value (derivative mk hk I Q b) x

def nextSupport (b : Rand μ A) : W :=
  down e (projection I Q (rekeyInput mk hk A b))

theorem derivative_meas (b : Rand μ A) : Measurable (derivative mk hk I Q b) :=
  (mix_marginal I Q).measurable _

theorem rekey_state (P : Law γ M) (h : StrictName r p) :
    StrictName (nextSupport mk hk e I Q) (nextName mk hk e I Q U) ∧
    (∀ b, Continuous (fun x => nextName mk hk e I Q U x b)) ∧
    ∀ a, ∀ᶠ x in residual (Point W),
      nextName mk hk e I Q U x (base μ A a) = p (stonePull (prefixMap e) x) a := by
  obtain ⟨hz,cz,old⟩ := named_density e I Q U P h
  exact ⟨⟨fun x => (hz.charge x).pull (rekeyInput mk hk A),
    fun b => hz.read (rekeyInput mk hk A b),fun b => hz.support (rekeyInput mk hk A b)⟩,
    fun b => cz (rekeyInput mk hk A b),old⟩

theorem rn_identity (x : Point M) (b : Rand μ A) {J : Set Γ} (mJ : MeasurableSet J) :
    ∫⁻ w in J, derivative mk hk I Q b (x,w) ∂γ =
      I.op x (fun y => Q.p y (rekeyInput mk hk A b ⊓ test γ A J)) :=
  (mix_marginal I Q).integral x _ mJ

omit [IsProbabilityMeasure γ] [MeasurableSpace.CountablyGenerated Γ] in
theorem rn_section {E : Set (Point A × Ω)} (m : MeasurableSet E)
    {J : Set Γ} (mJ : MeasurableSet J) :
    ∀ᶠ y in residual (Point A),
      Q.p y (rekeyInput mk hk A (event _ E m) ⊓ test γ A J) =
        γ (J ∩ k ⁻¹' fibre E y) := by
  rw [test_eq _ _ mJ,inf_comm]
  exact Q.mass _ ((measurable_snd mJ).inter
    ((measurable_fst.prodMk (mk.comp measurable_snd)) m))

theorem support_zero (b : Rand γ A) :
    projection I Q b = ⊥ ↔ ∀ᶠ x in residual (Point M), mix I Q x b = 0 := by
  let H := mix_marginal I Q
  have e := positive_inter (μ := γ) (H.measurable b)
    (show MeasurableSet (univ : Set (Point M × Γ)) from MeasurableSet.univ)
  change projection I Q b ⊓ ⊤ = ⊥ ↔ _ at e
  rw [inf_top_eq] at e
  apply e.trans
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  have k : mix I Q x (test γ A univ) = 1 :=
    ((H.slices x).law _ MeasurableSet.univ).trans measure_univ
  change (∫⁻ w in univ, H.density b (x,w) ∂γ) = 0 ↔ _
  rw [H.integral x b MeasurableSet.univ,(mix_charge I Q x).full_cut k]

theorem positive_name (h : StrictName r p) {a : A} (ne : r a ≠ ⊥)
    {b : Rand γ A} {δ : ℝ≥0∞} (pos : 0 < δ) (fin : δ ≠ ∞)
    (lb : ∀ y : Point A, y a → δ ≤ Q.p y b) : down e (projection I Q b) ≠ ⊥ := by
  intro zero
  have ez : projection I Q b = ⊥ := e.symm.injective (zero.trans (BotHomClass.map_bot e.symm).symm)
  have all := ((support_zero I Q b).mp ez).and ((h.support a).and (I.lower fin lb))
  obtain ⟨x,hx,off,hp,l⟩ :=
    (dense_of_mem_residual all).inter_open_nonempty _ (trace_open _) (point_of_pos ne)
  exact (ENNReal.mul_pos pos.ne' (hp.mpr hx).ne').not_ge (l.trans_eq off)

theorem rekey_positive [IsProbabilityMeasure μ] (h : StrictName r p)
    {E : Set (Point A × Ω)} (m : MeasurableSet E) (J : Set Ω)
    (ac : μ.restrict J ≪ γ.map k) {a : A} (ne : r a ≠ ⊥)
    {ε : ℝ≥0∞} (pos : 0 < ε)
    (lb : ∀ᶠ y in residual (Point A), y a → ε ≤ μ (fibre E y ∩ J)) :
    nextSupport mk hk e I Q (event _ E m) ≠ ⊥ := by
  obtain ⟨δ,pδ,fin,l⟩ := transport_lower mk hk Q m J ac a pos lb
  exact positive_name e I Q h ne pδ fin l

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
