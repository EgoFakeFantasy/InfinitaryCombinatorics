import Formalizations.UniversalNull.DenseIdentities

/-! Coherence on old Boolean elements already gives coherence on all
bounded real names. A clopen cut can be taken before either reading. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {A B M N : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    {p : Point M → A → ℝ≥0∞} {q : Point N → B → ℝ≥0∞}
    (I : NameIntegral p) (K : NameIntegral q)
    (i : CompleteLatticeHom A B) (j : CompleteLatticeHom M N)

def Coherent (p : Point M → A → ℝ≥0∞) (q : Point N → B → ℝ≥0∞) :=
  ∀ a, ∀ᶠ x in residual (Point N), q x (i a) = p (stonePull j.toBoundedLatticeHom x) a

theorem Coherent.support {r : A → M} {s : B → N}
    (hp : StrictName r p) (hq : StrictName s q) (h : Coherent i j p q) (a : A) :
    s (i a) = j (r a) := by
  have eq : ∀ᶠ x in residual (Point N), x (s (i a)) ↔ x (j (r a)) := by
    filter_upwards [h a,hq.support (i a),(residual_pull j.toBoundedLatticeHom _
      (Relative.proj_gc j)).eventually (hp.support a)] with x e hx hy
    rw [← hx,e]
    exact hy
  exact le_antisymm ((trace_residual_le _ _).mp (eq.mono fun _ h => h.mp))
    ((trace_residual_le _ _).mp (eq.mono fun _ h => h.mpr))

theorem Coherent.integral (h : Coherent i j p q) {F : Point A → ℝ≥0∞}
    (c : Continuous F) {b : ℝ≥0∞} (nb : b ≠ ∞) (bd : ∀ y, F y ≤ b) :
    K.massOp.run ((along i.toBoundedLatticeHom).run F) =
      (along j.toBoundedLatticeHom).run (I.massOp.run F) := by
  apply (K.massOp.comp (along i.toBoundedLatticeHom)).stone
    ((along j.toBoundedLatticeHom).comp I.massOp) _ c nb bd
  intro a
  simp only [MassOp.comp,along_bit]
  apply equal_continuous (K.cont _) ((I.cont _).comp (continuous_pull _))
  filter_upwards [K.read (i a),h a,(residual_pull j.toBoundedLatticeHom _
    (Relative.proj_gc j)).eventually (I.read a)] with x hx e hy
  exact hx.trans (e.trans hy.symm)

def cutOp (w : M) := mask (traceSet w) (trace_open w).measurableSet

theorem cut_cont (w : M) {f : Point M → ℝ≥0∞} (cf : Continuous f) :
    Continuous ((cutOp w).run f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto ((traceSet w).indicator f) (𝓝 x) (𝓝 ((traceSet w).indicator f x))
  by_cases h : x ∈ traceSet w
  · rw [indicator_of_mem h]
    apply (cf.continuousAt (x := x)).tendsto.congr'
    filter_upwards [(trace_open w).mem_nhds h] with y hy
    exact (indicator_of_mem hy f).symm
  rw [indicator_of_notMem h]
  apply tendsto_const_nhds.congr'
  filter_upwards [((stoneLabel w).property.1.isOpen_compl.mem_nhds h)] with y hy
  exact (indicator_of_notMem (show y ∉ traceSet w from hy) f).symm

open Classical in
theorem cut_integral (z : B) (w : N)
    (h : ∀ a, ∀ᶠ x in residual (Point N), q x (i a ⊓ z) =
      if x w then p (stonePull j.toBoundedLatticeHom x) a else 0)
    {F : Point A → ℝ≥0∞} (c : Continuous F) {b : ℝ≥0∞} (nb : b ≠ ∞) (bd : ∀ y, F y ≤ b) :
    K.massOp.run ((cutOp z).run ((along i.toBoundedLatticeHom).run F)) =
      (cutOp w).run ((along j.toBoundedLatticeHom).run (I.massOp.run F)) := by
  apply (K.massOp.comp ((cutOp z).comp (along i.toBoundedLatticeHom))).stone
    ((cutOp w).comp ((along j.toBoundedLatticeHom).comp I.massOp)) _ c nb bd
  intro a
  have eq : (cutOp z).run (bit (traceSet (i.toBoundedLatticeHom a))) = bit (traceSet (i.toBoundedLatticeHom a ⊓ z)) := by
    unfold cutOp
    rw [masked_bit,trace_inf,inter_comm]
  simp only [MassOp.comp,along_bit,eq]
  apply equal_continuous (K.cont _) (cut_cont _ ((I.cont _).comp (continuous_pull _)))
  filter_upwards [K.read (i a ⊓ z),h a,(residual_pull j.toBoundedLatticeHom _
    (Relative.proj_gc j)).eventually (I.read a)] with x hx e hy
  apply (hx.trans e).trans
  change _ = (traceSet w).indicator _ x
  by_cases hw : x w
  · rw [ite_eq_left hw,indicator_of_mem (show x ∈ traceSet w from hw)]
    exact hy.symm
  rw [ite_eq_right hw,indicator_of_notMem (show x ∉ traceSet w from hw)]

variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mass_cut (H : Set Ω) (v : Extension μ A) (a : A) :
    massAt μ H (v ⊓ extend μ A a) = (cutOp a).run (massAt μ H v) := by
  let P := distribution μ A
  unfold massAt
  rw [integrate_trace,integrate_trace,InfHomClass.map_inf,← inf_assoc]
  funext x
  let d := test μ A H ⊓ present μ A v
  change P.p x (d ⊓ base μ A a) = (traceSet a).indicator (fun y => P.p y d) x
  have e := congrFun (P.strict.pin P.cont (base μ A) P.adj a) x
  by_cases hx : x ∈ traceSet a
  · rw [indicator_of_mem hx] at e ⊢
    exact (P.strict.charge x).full_cut e _
  rw [indicator_of_notMem hx] at e ⊢
  exact bot_unique (((P.strict.charge x).mono inf_le_right).trans_eq e)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
