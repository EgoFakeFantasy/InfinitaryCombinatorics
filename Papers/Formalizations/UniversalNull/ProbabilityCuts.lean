import Formalizations.UniversalNull.RationalCuts
import Formalizations.UniversalNull.FiniteCoordinates

/-! Only countably many tests occur in the code, including the
uniform certificate of diffuseness. No ambient measure is a parameter
of the validity predicate. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

abbrev LawCuts := Window → ℚ → Prop

def CutValid (P : LawCuts) : Prop :=
  (∀ W, ClosedUnitCut (P W)) ∧
  (∀ r, P ⊤ r ↔ 1 ≤ r) ∧
  (∀ W V : Window, Disjoint (W : Set Bits) V → ∀ q r : ℚ,
    (P W q → P V r → P (W ⊔ V) (q+r)) ∧
    (¬ P W q → ¬ P V r → ¬ P (W ⊔ V) (q+r))) ∧
  ∀ j, ∃ k, ∀ W, Narrow k W → P W (precision j)

def lawCuts (μ : Measure Bits) : LawCuts :=
  fun W r => (μ (W : Set Bits)).toReal ≤ (r : ℝ)

theorem lawCuts_precision (μ : Measure Bits) [IsFiniteMeasure μ] (j : ℕ) (W : Window) :
    lawCuts μ W (precision j) ↔ μ (W : Set Bits) ≤ budget j :=
  precision_iff (measure_ne_top μ _) j

theorem lawCuts_valid (μ : Measure Bits) [IsProbabilityMeasure μ] [NoAtoms μ] :
    CutValid (lawCuts μ) := by
  refine ⟨fun W => closed_unit_real ENNReal.toReal_nonneg ?_,fun r => ?_,
    fun W V d q r => ?_,fun j => ?_⟩
  · simpa using ENNReal.toReal_mono (by simp : μ Set.univ ≠ ∞)
      (measure_mono (subset_univ (W : Set Bits)))
  · simp [lawCuts]
    exact_mod_cast Iff.rfl
  · unfold lawCuts
    rw [Clopens.coe_sup,measure_union d V.isClopen.isOpen.measurableSet,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),Rat.cast_add]
    exact ⟨fun a b => add_le_add a b,fun a b => not_le.mpr (add_lt_add
      (not_le.mp a) (not_le.mp b))⟩
  obtain ⟨k,h⟩ := narrow_diffuse.mp (inferInstance : NoAtoms μ) j
  exact ⟨k,fun W w => (lawCuts_precision μ j W).mpr (h W w)⟩

theorem CutValid.realize {P : LawCuts} (h : CutValid P) :
    ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧ NoAtoms μ ∧ P = lawCuts μ := by
  choose a pos one e using fun W => (h.1 W).real
  have unit : a ⊤ = 1 := by
    apply le_antisymm (one ⊤)
    by_contra! g
    obtain ⟨r,t,f⟩ := exists_rat_btwn g
    have k := (h.2.1 r).mp ((e ⊤ r).mpr t.le)
    exact f.not_ge (by exact_mod_cast k)
  have add (W V : Window) (d : Disjoint (W : Set Bits) V) :
      a (W ⊔ V) = a W + a V := by
    apply cut_sum
    · intro q r b c
      rw [← Rat.cast_add]
      exact (e _ _).mp ((h.2.2.1 W V d q r).1 ((e _ _).mpr b) ((e _ _).mpr c))
    intro q r b c
    rw [← Rat.cast_add,← not_le,← e]
    exact (h.2.2.1 W V d q r).2 (fun v => b.not_ge ((e _ _).mp v))
      (fun v => c.not_ge ((e _ _).mp v))
  obtain ⟨ν,o,m⟩ := clopen_extension a pos unit add
  have ep : P = lawCuts ν := by
    funext W r
    exact propext ((e W r).trans (by rw [lawCuts,m]))
  refine ⟨ν,o,narrow_diffuse.mpr (fun j => ?_),ep⟩
  obtain ⟨k,w⟩ := h.2.2.2 j
  rw [ep] at w
  exact ⟨k,fun V l => (lawCuts_precision ν j V).mp (w _ l)⟩

theorem cutValid_iff (P : LawCuts) :
    CutValid P ↔ ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧ NoAtoms μ ∧ P = lawCuts μ := by
  refine ⟨CutValid.realize,?_⟩
  rintro ⟨μ,o,n,rfl⟩
  exact lawCuts_valid _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
