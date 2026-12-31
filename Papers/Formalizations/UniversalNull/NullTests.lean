import Formalizations.UniversalNull.WindowNull
import Formalizations.UniversalNull.NullProduct
import Formalizations.UniversalNull.NullRandom

/-! One common digit sequence for the entire list. Only the applications
to real names and unboundedness are required by the separation argument. -/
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
variable {L : Type u} {P : L → NullHull μ M} {d : Digits N}

structure NullTests (i : CompleteLatticeHom M N) (P : L → NullHull μ M)
    (d : Digits N) : Prop where
  unbounded : Often i d.above
  list : ∀ r, Often i ((P r).cover i d)

theorem null_birth (a : Measure ℕ) [IsProbabilityMeasure a] (ha : ∀ n, 0 < a {n})
    (P : L → NullHull μ M) :
    ∃ d, NullTests (Grove.base (extend a M)) P d := by
  obtain ⟨d,h⟩ := grove_digits a ha M
  exact ⟨d,d.above_often h,fun r => (P r).birth d h⟩

theorem NullTests.points (h : NullTests i P d) (x : ℕ → M) :
    i (⨆ r, (P r).belongs x) ≤ inNull μ d (i ∘ x) := by
  rw [_root_.map_iSup]
  exact iSup_le fun r => (P r).covered i d (h.list r) x

theorem Digits.above_up (f : CompleteLatticeHom M N) (g : Digits M) (j n : ℕ) :
    f (g.above j n) = (g.up f).above j n := by
  simp only [above,up,_root_.map_iSup]

theorem NullTests.random (h : NullTests i P d)
    {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] :
    NullTests (rebase γ i) (fun r => (P r).up (extend γ M)) (d.up (extend γ N)) := by
  constructor
  · simpa only [Digits.above_up] using h.unbounded.random γ d.above_dec
  intro r
  simpa only [(P r).cover_up i d _ _ _ (fun t => (rebase_comm γ i t).symm)] using
    (h.list r).random γ ((P r).cover_dec i d)

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    {f : CompleteLatticeHom R M} {g : CompleteLatticeHom R W} {t : CompleteLatticeHom R N}

theorem NullTests.product (h : NullTests i P d) (c : Columns f g) (b : Columns t g)
    (hi : Function.Injective i) (e : ∀ v, i (f v) = t v) :
    NullTests (carry c b i hi e) (fun r => (P r).up c.left) (d.up b.left) := by
  constructor
  · simpa only [Digits.above_up] using h.unbounded.product c b hi e
  intro r
  simpa only [(P r).cover_up i d c.left b.left (carry c b i hi e)
    (fun z => (carry_left c b i hi e z).symm)] using (h.list r).product c b hi e

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
