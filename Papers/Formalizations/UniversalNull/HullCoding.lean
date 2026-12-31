import Formalizations.UniversalNull.SingletonHull
import Formalizations.UniversalNull.HullReading

/-! Every outer null subset is covered by such a code. Conversely a
Borel reading of valid codes on the lower space gives a Boolean name of
the required form. -/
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

theorem hull_cofinal [IsFiniteMeasure μ] {A : Set Bits} (h : μ A = 0) :
    ∃ V, ValidHull μ V ∧ A ⊆ hullSet V := by
  classical
  have k (j) : μ A < budget j := by
    rw [h]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  choose U b op m using fun j => Set.exists_isOpen_lt_of_lt _ _ (k j)
  let w (j n) : Window := if (windowAt n : Set Bits) ⊆ U j then windowAt n else ⊥
  let V (j n) := (Finset.range n).sup (w j)
  have sub (j n) : (V j n : Set Bits) ⊆ U j := by
    unfold V
    induction Finset.range n using Finset.induction_on with
    | empty => exact empty_subset _
    | @insert a s ha ih =>
      rw [Finset.sup_insert,Clopens.coe_sup]
      apply union_subset _ ih
      unfold w
      split
      · assumption
      exact empty_subset _
  refine ⟨V,⟨fun j n => (measure_mono (sub j n)).trans (m j).le,
    fun j _ _ l => Finset.sup_mono (Finset.range_mono l)⟩,?_⟩
  intro x hx
  refine mem_iInter.mpr fun j => ?_
  obtain ⟨W,s,xw,l⟩ := compact_exists_isClopen_in_isOpen (op j) (b j hx)
  obtain ⟨n,e⟩ := windowAt_surj ⟨W,s⟩
  have eq : w j n = (⟨W,s⟩ : Window) := by
    unfold w
    rw [e]
    exact if_pos l
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  have z : w j n ≤ V j (n+1) := Finset.le_sup (f := w j) (Finset.mem_range.mpr n.lt_succ_self)
  rw [eq] at z
  exact SetLike.coe_subset_coe.mpr z xw

theorem hull_of_reading (V : Point M → ℕ → ℕ → Window)
    (m : ∀ j n W, MeasurableSet {w | V w j n = W})
    (v : ∀ᶠ w in residual (Point M), ValidHull μ (V w)) :
    ∃ p : NullHull μ M, ∀ᶠ w in residual (Point M), p.read w = V w := by
  letI := countable_windows
  choose y h using fun j n W => trace_rep _ (m j n W)
  have a : ∀ᶠ w in residual (Point M), ∀ j n W, w (y j n W) ↔ V w j n = W :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr (h j n)
  have s (b : M) (nb : b ≠ ⊥) :
      ∃ w : Point M, w b ∧ (∀ j n W, w (y j n W) ↔ V w j n = W) ∧ ValidHull μ (V w) :=
    (dense_of_mem_residual (a.and v)).inter_open_nonempty _ (trace_open _) (point_of_pos nb)
  have t (j n) : (⨆ W, y j n W) = ⊤ := by
    apply top_unique
    apply (trace_residual_le _ _).mp
    filter_upwards [a] with w l _
    exact (trace_le _ _).mpr (le_iSup (y j n) (V w j n)) ((l _ _ _).mpr rfl)
  have mono (j n k) (le : n ≤ k) (W U) (ne : y j n W ⊓ y j k U ≠ ⊥) : W ≤ U := by
    obtain ⟨w,r,l,hv⟩ := s _ ne
    rw [InfHomClass.map_inf] at r
    rw [← (l _ _ _).mp r.1,← (l _ _ _).mp r.2]
    exact hv.2 j le
  have sm (j n W) (ne : y j n W ≠ ⊥) : μ (W : Set Bits) ≤ budget j := by
    obtain ⟨w,r,l,hv⟩ := s _ ne
    rw [← (l _ _ _).mp r]
    exact hv.1 j n
  have sep (j n W U) (ne : W ≠ U) : y j n W ⊓ y j n U = ⊥ := by
    by_contra bad
    exact ne (le_antisymm (mono j n n le_rfl _ _ bad)
      (mono j n n le_rfl _ _ (by rwa [inf_comm])))
  let p : NullHull μ M := ⟨y,t,sep,sm,mono⟩
  refine ⟨p,?_⟩
  filter_upwards [p.decides,a] with w f g
  exact funext fun j => funext fun n => (f j n _).mp ((g j n _).mpr rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
