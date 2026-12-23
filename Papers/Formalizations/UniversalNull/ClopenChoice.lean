import Formalizations.UniversalNull.DenseWindows

/-! Countable measurable choice for clopen refinements, with an
arbitrary fallback on points where no witness exists. -/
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

structure ClopenChoice (X : Type u) [MeasurableSpace X] where
  val : X → Window
  meas : ∀ W, MeasurableSet {x | val x = W}

variable {X : Type u} [MeasurableSpace X]

theorem ClopenChoice.test (U : ClopenChoice X) (P : Window → Prop) :
    MeasurableSet {x | P (U.val x)} := by
  letI := countable_windows
  have h : {x | P (U.val x)} = ⋃ W : Window, ⋃ _ : P W, {x | U.val x = W} := by
    ext x
    simp [and_comm]
  rw [h]
  exact MeasurableSet.iUnion fun W => MeasurableSet.iUnion fun _ => U.meas W

def ClopenChoice.all (X : Type u) [MeasurableSpace X] : ClopenChoice X :=
  ⟨fun _ => ⊤,fun W => by by_cases e : (⊤ : Window) = W <;> simp [e]⟩

theorem ClopenChoice.select (P : X → Window → Prop)
    (m : ∀ W, MeasurableSet {x | P x W}) :
    ∃ f : ClopenChoice X, ∀ x, (∃ W, P x W) → P x (f.val x) := by
  classical
  letI := countable_windows
  let R (x : X) (n : ℕ) := P x (windowAt n) ∨ ¬ ∃ W, P x W
  have t (x) : ∃ n, R x n := by
    by_cases h : ∃ W, P x W
    · obtain ⟨W,u⟩ := h
      obtain ⟨n,rfl⟩ := windowAt_surj W
      exact ⟨n,Or.inl u⟩
    exact ⟨0,Or.inr h⟩
  have a : MeasurableSet {x | ∃ W, P x W} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion m
  have b : Measurable (fun x => Nat.find (t x)) :=
    measurable_find t fun k => (m _).union a.compl
  refine ⟨⟨fun x => windowAt (Nat.find (t x)),?_⟩,fun x h => (Nat.find_spec (t x)).resolve_right
    (not_not.mpr h)⟩
  intro W
  exact b (t := {n | windowAt n = W}) (Set.to_countable _).measurableSet

def refinesAt (V : ℕ → Window) (n : ℕ) (W T : Window) :=
  T ≤ W ∧ (∃ k ≥ n, T ≤ V k) ∧ (∃ b, T ≤ bitWindow n b)

variable (V : ℕ → Window)

theorem NullHull.Hits.refine (μ : Measure Bits) {W : Window} (n : ℕ)
    (h : H₀.Hits μ V x) (g : 0 < H₀.mass μ W x) :
    ∃ T, refinesAt V n W T ∧ 0 < H₀.mass μ T x := by
  obtain ⟨k,u,m⟩ := h W g n
  obtain ⟨b,w⟩ := H₀.split_bit μ n m
  exact ⟨_,⟨inf_le_left.trans inf_le_left,⟨k,u,inf_le_left.trans inf_le_right⟩,
    ⟨b,inf_le_right⟩⟩,w⟩

theorem NullHull.step_choices (μ : Measure Bits) [IsFiniteMeasure μ]
    (n : ℕ) (U : ClopenChoice (Point M)) :
    ∃ T : ClopenChoice (Point M), ∀ w, H₀.Hits μ V w → 0 < H₀.mass μ (U.val w) w →
      refinesAt V n (U.val w) (T.val w) ∧ 0 < H₀.mass μ (T.val w) w := by
  obtain ⟨T,b⟩ := ClopenChoice.select
    (fun w W => refinesAt V n (U.val w) W ∧ 0 < H₀.mass μ W w)
    (fun W => (U.test fun B => refinesAt V n B W).inter
      (measurableSet_lt measurable_const (H₀.mass_meas μ W)))
  exact ⟨T,fun w h g => b w (NullHull.Hits.refine H₀ V μ n h g)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
