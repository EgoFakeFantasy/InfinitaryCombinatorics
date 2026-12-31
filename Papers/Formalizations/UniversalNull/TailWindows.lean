import Formalizations.UniversalNull.AcceptedWindows
import Formalizations.UniversalNull.BudgetSum

/-! Replace a summable limsup by increasing finite unions covering
its tails. This works pointwise for the probability read at a
Stone point, including a probability whose name is not constant. -/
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


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable (u : WindowBound M) (d : Digits M)

def tailWindows (V : ℕ → Window) (j n : ℕ) : Window :=
  (Finset.range n).sup (fun k => V (k + (j + 1)))

theorem tailWindows_mono (V : ℕ → Window) (j : ℕ) : Monotone (tailWindows V j) :=
  fun _ _ l => Finset.sup_mono (Finset.range_mono l)

theorem tailWindows_meas {X : Type*} [MeasurableSpace X] {V : X → ℕ → Window}
    (h : ∀ j W, MeasurableSet {x | V x j = W}) (j n : ℕ) (W : Window) :
    MeasurableSet {x | tailWindows (V x) j n = W} := by
  classical
  letI := countable_windows
  induction n generalizing W with
  | zero => by_cases k : (⊥ : Window) = W <;> simp [tailWindows,k]
  | succ n ih =>
    have e : {x | tailWindows (V x) j (n+1) = W} =
        ⋃ A : Window, ⋃ B : Window, ⋃ _ : A ⊔ B = W,
          {x | V x (n + (j+1)) = A} ∩ {x | tailWindows (V x) j n = B} := by
      ext x
      simp only [tailWindows,Finset.range_add_one,Finset.sup_insert,mem_setOf_eq,mem_iUnion,
        exists_prop,mem_inter_iff]
      constructor
      · intro k
        exact ⟨_,_,k,rfl,rfl⟩
      rintro ⟨a,b,k,rfl,rfl⟩
      exact k
    rw [e]
    exact MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun B =>
      MeasurableSet.iUnion fun _ => (h _ _).inter (ih _)

theorem tailWindows_valid {V : ℕ → Window}
    (h : ∀ j, μ (V j : Set Bits) ≤ budget j) : ValidHull μ (tailWindows V) := by
  refine ⟨fun j n => ?_,tailWindows_mono V⟩
  have sub : (tailWindows V j n : Set Bits) ⊆ ⋃ k, (V (k + (j+1)) : Set Bits) := by
    unfold tailWindows
    induction Finset.range n using Finset.induction_on with
    | empty => exact empty_subset _
    | @insert a s ha ih =>
      rw [Finset.sup_insert,Clopens.coe_sup]
      exact union_subset (subset_iUnion (fun k => (V (k + (j + 1)) : Set Bits)) a) ih
  exact (measure_mono sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun k => h (k + (j+1))).trans_eq (budget_shift j)))

theorem tailWindows_mem {V : ℕ → Window} {x : Bits}
    (h : ∀ l, ∃ j ≥ l, x ∈ V j) : x ∈ hullSet (tailWindows V) := by
  refine mem_iInter.mpr fun j => ?_
  obtain ⟨m,h,k⟩ := h (j+1)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm (j+1) n] at k
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  have sub : V (n + (j+1)) ≤ tailWindows V j (n+1) :=
    Finset.le_sup (f := fun t => V (t + (j+1))) (Finset.mem_range.mpr n.lt_succ_self)
  exact sub k

theorem WindowBound.limsup_mem (a : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (u.limsup d a) →
      pointName a w ∈ hullSet (tailWindows (u.selected d w)) := by
  filter_upwards [u.hit_read d a,stone_limsup (u.hit d a)] with w g e h
  apply tailWindows_mem
  intro l
  obtain ⟨j,k,r⟩ := e.mp h l
  exact ⟨j,k,g j r⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
