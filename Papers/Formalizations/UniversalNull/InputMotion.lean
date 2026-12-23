import Formalizations.UniversalNull.RekeyInput

/-! Diagonal motion of arbitrary joint events. The input in the inverse
image is acted on contravariantly. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {μ : Measure Ω}
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

structure Motion (G Ω : Type*) [Group G] [MeasurableSpace Ω] (μ : Measure Ω) where
  k : G → Ω → Ω
  meas : ∀ g, Measurable (k g)
  ae : ∀ g, Tendsto (k g) (MeasureTheory.ae μ) (MeasureTheory.ae μ)
  one : ∀ w, k 1 w = w
  mul : ∀ g h w, k (g*h) w = k h (k g w)

def fixedMotion (G : Type*) [Group G] (μ : Measure Ω) : Motion G Ω μ :=
  ⟨fun _ => id,fun _ => measurable_id,fun _ => tendsto_id,fun _ => rfl,fun _ _ _ => rfl⟩

open KeyFiltration in
def inputMotion (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ)
    [IsProbabilityMeasure a] (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i}) :
    Motion Move Input (law b a) where
  k g w := g⁻¹ • w
  meas g := measurable_move _
  ae g := nonsingular b a hb ha _
  one w := by simp
  mul g h w := by simp [mul_smul]

theorem nonsingular_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ξ : Measure X} {ν : Measure Y} {k : X → Y} (m : Measurable k)
    (h : Tendsto k (ae ξ) (ae ν)) : QuasiMeasurePreserving k ξ ν := by
  refine ⟨m.aemeasurable,?_⟩
  intro S n
  let T := toMeasurable ν S
  have mt : MeasurableSet T := measurableSet_toMeasurable _ _
  have nt : ν T = 0 := (measure_toMeasurable _).trans n
  apply measure_mono_null (subset_toMeasurable _ S)
  rw [Measure.map_apply m mt]
  exact compl_mem_ae_iff.mp (h (compl_mem_ae_iff.mpr nt))

namespace Motion
variable (s : Motion G Ω μ)

theorem ns (g : G) : QuasiMeasurePreserving (s.k g) μ μ :=
  nonsingular_of_ae (s.meas g) (s.ae g)

theorem inverse_ac (g : G) : μ ≪ μ.map (s.k g) := by
  intro S n
  let T := toMeasurable (μ.map (s.k g)) S
  have mt : MeasurableSet T := measurableSet_toMeasurable _ _
  have nt : μ.map (s.k g) T = 0 := (measure_toMeasurable _).trans n
  rw [Measure.map_apply (s.meas g) mt] at nt
  have no := (s.ns g⁻¹).absolutelyContinuous nt
  rw [Measure.map_apply (s.meas _) ((s.meas _) mt)] at no
  apply measure_mono_null _ no
  intro w hw
  change s.k g (s.k g⁻¹ w) ∈ T
  rw [← s.mul,inv_mul_cancel,s.one]
  exact subset_toMeasurable _ S hw

variable (α : G → A ≃o A)

def action (g : G) : BoundedLatticeHom (Rand μ A) (Rand μ A) :=
  (rekeyInput (s.meas g) (s.ns g) A).comp
    (lift μ (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α g)))

theorem action_base (g : G) (a : A) :
    s.action α g (base μ A a) = base μ A (α g a) := rfl

def transform (g : G) (x : Point A × Ω) :=
  (stonePull (α g : BoundedLatticeHom A A) x.1,s.k g x.2)

theorem action_meas (g : G) : Measurable (s.transform α g) :=
  ((continuous_pull _).measurable.comp measurable_fst).prodMk ((s.meas g).comp measurable_snd)

theorem action_eq (g : G) (E) (m : MeasurableSet E) :
    s.action α g (event _ E m) =
      event _ (s.transform α g ⁻¹' E) (s.action_meas α g m) := rfl

theorem action_one (one : ∀ y, α 1 y = y) (t) : s.action α 1 t = t := by
  obtain ⟨E,m,rfl⟩ := event_rep _ t
  have e : s.transform α 1 = id := by
    funext x
    apply Prod.ext _ (s.one _)
    apply BoundedLatticeHom.ext
    intro a
    change x.1 (α 1 a) = x.1 a
    rw [one]
  rw [s.action_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w => by simp [e]

theorem action_mul (mul : ∀ g h y, α g (α h y) = α (g*h) y) (g h : G) (t) :
    s.action α g (s.action α h t) = s.action α (g*h) t := by
  obtain ⟨E,m,rfl⟩ := event_rep _ t
  have e (x) : s.transform α h (s.transform α g x) = s.transform α (g*h) x := by
    apply Prod.ext _ (s.mul g h _).symm
    apply BoundedLatticeHom.ext
    intro a
    change x.1 (α g (α h a)) = x.1 (α (g*h) a)
    rw [mul]
  rw [s.action_eq,s.action_eq,s.action_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w => by simp only [mem_preimage,e]

def iso (one : ∀ y, α 1 y = y) (mul : ∀ g h y, α g (α h y) = α (g*h) y) (g : G) :
    Rand μ A ≃o Rand μ A :=
  OrderIso.ofHomInv
    ⟨s.action α g,OrderHomClass.mono _⟩ ⟨s.action α g⁻¹,OrderHomClass.mono _⟩
    (by
      apply OrderHom.ext
      funext t
      exact (s.action_mul α mul g g⁻¹ t).trans (by rw [mul_inv_cancel]; exact s.action_one α one t))
    (by
      apply OrderHom.ext
      funext t
      exact (s.action_mul α mul g⁻¹ g t).trans (by rw [inv_mul_cancel]; exact s.action_one α one t))

end Motion

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
