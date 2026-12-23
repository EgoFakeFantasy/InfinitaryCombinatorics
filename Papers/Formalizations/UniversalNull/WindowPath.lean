import Formalizations.UniversalNull.ClopenChoice

/-! On the residual set of successful refinements, nested compact
sets give a point. The bit decisions made during the recursion
realize it as a real name in the same algebra. -/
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

open ProbabilityTheory
variable (ρ : Measure Bool) [IsProbabilityMeasure ρ]

variable (H₀ : NullHull 0 M)

variable (V : ℕ → Window)

theorem NullHull.path (μ : Measure Bits) [IsFiniteMeasure μ] :
    ∃ U : ℕ → ClopenChoice (Point M), ∀ w,
      H₀.Hits μ V w → 0 < H₀.mass μ ⊤ w →
      (∀ n, 0 < H₀.mass μ ((U n).val w) w) ∧
      ∀ n, refinesAt V n ((U n).val w) ((U (n+1)).val w) := by
  choose next f using H₀.step_choices V μ
  let U : ℕ → ClopenChoice (Point M) := Nat.rec (.all _) next
  refine ⟨U,fun w h z => ?_⟩
  have t (n) : 0 < H₀.mass μ ((U n).val w) w := by
    induction n with
    | zero => exact z
    | succ n ih => exact (f n (U n) w h ih).2
  exact ⟨t,fun n => (f n (U n) w h (t n)).1⟩

theorem NullHull.branch {U : ℕ → Window} {w : Point M}
    (g : ∀ n, 0 < H₀.mass μ (U n) w)
    (h : ∀ n, refinesAt V n (U n) (U (n+1))) :
    ∃ z ∈ H₀.remainder w, (∀ i, z i = true ↔ U (i+1) ≤ bitWindow i true) ∧
      ∀ l, ∃ n ≥ l, z ∈ V n := by
  let T (n : ℕ) := H₀.remainder w ∩ (U n : Set Bits)
  have k (n) : IsClosed (T n) :=
    (H₀.remainder_closed w).inter (U n).isClopen.isClosed
  have d (n) : T (n+1) ⊆ T n := inter_subset_inter_right _ (h n).1
  have a (n) : (T n).Nonempty := nonempty_of_measure_ne_zero (g n).ne'
  obtain ⟨z,t⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T d a (k 0).isCompact k
  have l (n) := mem_iInter.mp t n
  refine ⟨z,(l 0).1,fun i => ⟨?_,fun p => p (l (i+1)).2⟩,fun i => ?_⟩
  · intro u
    obtain ⟨b,s⟩ := (h i).2.2
    have e : z i = b := s (l (i+1)).2
    exact (e.symm.trans u) ▸ s
  obtain ⟨n,u,s⟩ := (h i).2.1
  exact ⟨n,u,s (l (i+1)).2⟩

theorem NullHull.path_name (μ : Measure Bits) [IsFiniteMeasure μ]
    (m : ∀ᶠ w in residual (Point M), 0 < H₀.mass μ ⊤ w)
    (r : ∀ᶠ w in residual (Point M), H₀.Hits μ V w) :
    ∃ y : ℕ → M, H₀.belongs y = ⊥ ∧
      ∀ᶠ w in residual (Point M), ∀ l, ∃ n ≥ l, pointName y w ∈ V n := by
  obtain ⟨U,f⟩ := H₀.path V μ
  choose y b using fun i => trace_rep _ ((U (i+1)).test (fun T => T ≤ bitWindow i true))
  have e : ∀ᶠ w in residual (Point M), pointName y w ∈ H₀.remainder w ∧
      ∀ l, ∃ n ≥ l, pointName y w ∈ V n := by
    filter_upwards [m,r,eventually_countable_forall.mpr b] with w u h g
    obtain ⟨a,t⟩ := f w h u
    obtain ⟨z,q,k,l⟩ := H₀.branch V (U := fun i => (U i).val w) a t
    have eq : pointName y w = z := by
      funext i
      exact Bool.eq_iff_iff.mpr (((pointName_bit y w i).trans (g i)).trans (k i).symm)
    rw [eq]
    exact ⟨q,l⟩
  exact ⟨y,H₀.remainder_avoids y (e.mono fun _ t => t.1),e.mono fun _ t => t.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
