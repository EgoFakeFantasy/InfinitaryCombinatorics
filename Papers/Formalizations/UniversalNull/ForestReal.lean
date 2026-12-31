import Formalizations.UniversalNull.RealSeparation
import Formalizations.UniversalNull.Transport
import Formalizations.UniversalNull.TableDecisions

/-! Continuous Cantor-valued sample names. For a name splitting below
every condition we obtain simultaneous injectivity on all inputs in a
residual set of forests. In particular the law at key zero is atomless. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable {T : Type u} [CompleteBooleanAlgebra T] (x : ℕ → T)

open Classical in
def forestReal (w : World (Point T)) (y : Input) : Bits :=
  fun n => if seen w y (stoneIso T (x n)) then true else false

theorem forestReal_bit (w : World (Point T)) (y : Input) (n : ℕ) :
    forestReal x w y n = true ↔ seen w y (stoneIso T (x n)) := by
  simp [forestReal]

theorem forestReal_measurable :
    Measurable (fun z : World (Point T) × Input => forestReal x z.1 z.2) := by
  refine Measurable.of_eval fun n => ?_
  have ms : MeasurableSet {z : World (Point T) × Input | seen z.1 z.2 (stoneIso T (x n))} := by
    have e : {z : World (Point T) × Input | seen z.1 z.2 (stoneIso T (x n))} =
        ⋃ c : Cell, mark (stoneIso T (x n)) c ×ˢ cyl c := by
      ext z
      simp [seen,and_comm]
    rw [e]
    exact MeasurableSet.iUnion fun c => (mark_open _ _).measurableSet.prod (cyl_measurable c)
  exact Measurable.ite ms measurable_const measurable_const

theorem forestReal_decided :
    ∀ᶠ w in residual (World (Point T)), ∀ y n, forestReal x w y n = true ↔ w.val y (x n) := by
  filter_upwards [eventually_countable_forall.mpr
    (fun n => seen_decides (stoneIso T (x n)))] with w hw
  exact fun y n => (forestReal_bit x w y n).trans (hw n y)

theorem forestReal_continuous :
    ∀ᶠ w in residual (World (Point T)), Continuous (forestReal x w) := by
  filter_upwards [forestReal_decided x,eventually_countable_forall.mpr
    (fun n => seen_decides (stoneIso T (x n)ᶜ))] with w hw hc
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun y => ?_
  apply (tendsto_const_nhds (x := forestReal x w y n)).congr'
  by_cases h : w.val y (x n)
  · obtain ⟨c,hy,m⟩ := (forestReal_bit x w y n).mp ((hw y n).mpr h)
    filter_upwards [(cyl_open c).mem_nhds hy] with z hz
    exact ((hw y n).mpr h).trans ((hw z n).mpr (m z hz)).symm
  have comp : w.val y ((x n)ᶜ) := by rw [map_compl']; exact h
  obtain ⟨c,hy,m⟩ := (hc n y).mpr comp
  filter_upwards [(cyl_open c).mem_nhds hy] with z hz
  have notz : ¬ w.val z (x n) := by
    have a : w.val z ((x n)ᶜ) := m z hz
    rwa [map_compl'] at a
  exact (Bool.eq_false_iff.mpr (mt (hw y n).mp h)).trans
    (Bool.eq_false_iff.mpr (mt (hw z n).mp notz)).symm

theorem forestReal_injective (s : splitsReal x) :
    ∀ᶠ w in residual (World (Point T)), Function.Injective (forestReal x w) := by
  filter_upwards [forestReal_decided x,hit_distinct (split_dense x s)] with w hw hd
  intro y z eq
  by_contra ne
  let f : Bool → Input := fun i => if i then z else y
  have hf : Function.Injective f := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  obtain ⟨u,⟨n,h⟩,r⟩ := hd f hf
  obtain ⟨c,hy,a⟩ := r false
  obtain ⟨d,hz,b⟩ := r true
  apply h (w.val y) (a y hy) (w.val z) (b z hz)
  rw [← hw,← hw,eq]

def keyZero (w : World (Point T)) (z : Bits) := forestReal x w (0,z)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hb ha in
theorem bits_no_point : NullSingletonClass (bits b) := by
  constructor
  intro z
  have e := input_singleton b a hb (0,z)
  rw [law,← singleton_prod_singleton,Measure.prod_prod] at e
  exact (mul_eq_zero.mp e).resolve_left (ha 0).ne'

include hb ha in
theorem keyZero_atomless (h : splitsReal x) :
    ∀ᶠ w in residual (World (Point T)), Continuous (keyZero x w) ∧
      NoAtoms ((bits b).map (keyZero x w)) := by
  letI := bits_no_point b a hb ha
  filter_upwards [forestReal_continuous x,forestReal_injective x h] with w c k
  have cf : Continuous (keyZero x w) := c.comp (continuous_const.prodMk continuous_id)
  exact ⟨cf,Transport.atomless_map _ univ (by simp) _ cf.measurable
    (fun _ _ _ _ e => congrArg Prod.snd (k e))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
