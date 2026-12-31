import Formalizations.UniversalNull.ThinWindow
import Formalizations.UniversalNull.ChargedJoins

/-! Diagonalize over all clopen windows, mass thresholds and
starting indices. Countably many applications of Stone reading
give one residual set on which all requirements hold. -/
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

variable {p : M → ℝ≥0∞} (c : Charge p) (pos : ∀ v, v ≠ ⊥ → 0 < p v)

def NullHull.Hits (μ : Measure Bits) (H₀ : NullHull 0 M)
    (V : ℕ → Window) (w : Point M) :=
  ∀ W : Window, 0 < H₀.mass μ W w → ∀ l, ∃ n ≥ l, 0 < H₀.mass μ (W ⊓ V n) w

theorem NullHull.dense_windows [NullSingletonClass (bits ρ)] (s : Charged M) :
    ∃ V : ℕ → Window, (∀ n, bits ρ (V n : Set Bits) ≤ budget n) ∧
      ∀ᶠ w in residual (Point M), H₀.Hits (bits ρ) V w := by
  obtain ⟨p,c,pos⟩ := s
  choose V b d h r using fun n : ℕ =>
    H₀.thin ρ c (windowAt n.unpair.1) n n.unpair.2.unpair.1 n.unpair.2.unpair.2
  have step (i k l : ℕ) :
      ∀ᶠ w in residual (Point M), budget k ≤ H₀.mass (bits ρ) (windowAt i) w →
        ∃ n ≥ l, 0 < H₀.mass (bits ρ) (windowAt i ⊓ V n) w := by
    let f (m : ℕ) := Nat.pair i (Nat.pair k m)
    have u (m) : p (d (f m)) < budget m := by simpa [f] using h (f m)
    filter_upwards [decreasing_charge c pos u l,eventually_countable_forall.mpr r]
      with w a t v
    obtain ⟨m,e,g⟩ := a
    refine ⟨f m,(e.trans (Nat.right_le_pair k m)).trans (Nat.right_le_pair _ _),
      pos_iff_ne_zero.mpr (fun z => g ?_)⟩
    apply (t (f m)).mpr
    simpa only [f,Nat.unpair_pair] using
      (show H₀.misses (bits ρ) (windowAt i) (V (f m)) k w from ⟨v,z⟩)
  refine ⟨V,b,?_⟩
  filter_upwards [eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun k => eventually_countable_forall.mpr (step i k)]
    with w h W m l
  obtain ⟨i,rfl⟩ := windowAt_surj W
  obtain ⟨k,u⟩ := small_budget m
  exact h i k l u.le

def bitWindow (n : ℕ) (b : Bool) : Window :=
  ⟨{x | x n = b},(isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply n)⟩

theorem NullHull.split_bit (μ : Measure Bits) {W : Window} (n : ℕ)
    (m : 0 < H₀.mass μ W x) :
    ∃ b, 0 < H₀.mass μ (W ⊓ bitWindow n b) x := by
  by_contra! h
  have z (b) : μ (H₀.remainder x ∩ (↑(W ⊓ bitWindow n b) : Set Bits)) = 0 :=
    nonpos_iff_eq_zero.mp (h b)
  apply m.ne'
  apply measure_mono_null _ (measure_iUnion_null z)
  exact fun y l => mem_iUnion.mpr ⟨y n,l.1,l.2,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
