import Formalizations.UniversalNull.WindowNull

/-! Semantics of the listed hulls. Valid approximations describe a
null G-delta set. The evaluation of membership is residual separately
for every real name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {μ : Measure Bits}

def ValidHull (μ : Measure Bits) (V : ℕ → ℕ → Window) :=
  (∀ j n, μ (V j n : Set Bits) ≤ budget j) ∧ ∀ j, Monotone (V j)

def hullSet (V : ℕ → ℕ → Window) := ⋂ j, ⋃ n, (V j n : Set Bits)

theorem hullSet_meas (V : ℕ → ℕ → Window) : MeasurableSet (hullSet V) :=
  MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n => (V j n).isClopen.isOpen.measurableSet

theorem ValidHull.null {V : ℕ → ℕ → Window} (h : ValidHull μ V) : μ (hullSet V) = 0 := by
  have b (j) : μ (hullSet V) ≤ budget j := by
    have m : Monotone (fun n => (V j n : Set Bits)) := fun _ _ e => h.2 j e
    apply (measure_mono (iInter_subset (fun k => ⋃ n, (V k n : Set Bits)) j)).trans
    rw [m.measure_iUnion]
    exact iSup_le (h.1 j)
  by_contra n
  exact ne_top_of_le_ne_top budget_finite (ENNReal.tsum_le_tsum b)
    (ENNReal.tsum_const_eq_top_of_ne_zero n)

open Classical in
def NullHull.read (p : NullHull μ M) (w : Point M) (j n : ℕ) : Window :=
  if h : ∃ W, w (p.val j n W) then h.choose else ⊥

theorem NullHull.decides (p : NullHull μ M) :
    ∀ᶠ w in residual (Point M), ∀ j n W, w (p.val j n W) ↔ p.read w j n = W := by
  filter_upwards [eventually_countable_forall.mpr (fun j =>
    eventually_countable_forall.mpr (fun n => stone_exists (p.val j n)))] with w h
  intro j n W
  have e := (h j n).mp (by rw [p.total]; simp)
  have k : w (p.val j n (p.read w j n)) := by rw [read,dif_pos e]; exact e.choose_spec
  refine ⟨fun a => ?_,fun b => b ▸ k⟩
  by_contra no
  have z : w (p.val j n (p.read w j n) ⊓ p.val j n W) := by
    rw [InfHomClass.map_inf]; exact ⟨k,a⟩
  simp [p.sep _ _ _ _ no] at z

theorem NullHull.valid (p : NullHull μ M) :
    ∀ᶠ w in residual (Point M), ValidHull μ (p.read w) := by
  filter_upwards [p.decides] with w h
  have pos (j n) : w (p.val j n (p.read w j n)) := (h _ _ _).mpr rfl
  constructor
  · exact fun j n => p.small j n _ (fun e => by simpa [e] using pos j n)
  intro j n m le
  apply p.inc j n m le
  intro e
  have t : w (p.val j n (p.read w j n) ⊓ p.val j m (p.read w j m)) := by
    rw [InfHomClass.map_inf]; exact ⟨pos j n,pos j m⟩
  simp [e] at t

theorem NullHull.belongs_read (p : NullHull μ M) (x : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (p.belongs x) ↔ pointName x w ∈ hullSet (p.read w) := by
  have r (j n) : ∀ᶠ w in residual (Point M), w (p.approx x j n) ↔
      pointName x w ∈ p.read w j n := by
    filter_upwards [p.decides,stone_exists (fun W => p.val j n W ⊓ inWindow x W)] with w h e
    have k (W : Window) : w (inWindow x W) ↔ pointName x w ∈ W := Set.ext_iff.mp (trace_window x W) w
    unfold approx
    rw [e]
    simp only [InfHomClass.map_inf,inf_Prop_eq,h,k,exists_eq_left']
  filter_upwards [stone_all (fun j => ⨆ n, p.approx x j n),
    eventually_countable_forall.mpr (fun j => stone_exists (p.approx x j)),
    eventually_countable_forall.mpr (fun j => eventually_countable_forall.mpr (r j))] with w a b c
  simp only [belongs,hullSet,a,b,c,mem_iInter,mem_iUnion,SetLike.mem_coe]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
