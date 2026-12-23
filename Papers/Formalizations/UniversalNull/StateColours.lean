import Formalizations.UniversalNull.ChargeThresholds

/-! The same alphabet codes Stone points, numerical state names
and random values. Coding random values by all cylinder cuts makes
the extension of the colour-preserving arrow canonical. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

open MeasurableSpace Synchronous
variable {Z : Type u} [CompleteBooleanAlgebra Z]

def Ink.stone (u : Ink Q) (x : Point Q) : Set Label.{u} :=
  {c | ∃ a, x a ∧ u a = c}

theorem Ink.stone_mem (u : Ink Q) (x : Point Q) (a : Q) :
    u a ∈ Ink.stone u x ↔ x a := by
  refine ⟨?_,fun h => ⟨a,h,rfl⟩⟩
  rintro ⟨b,e,z⟩
  exact u.injective z ▸ e

abbrev StateTable := ChargeTests.{u}

def Ink.state (u : Ink Q) (v : Ink R) (p : Point R → Q → ℝ≥0∞) : StateTable.{u} :=
  Ink.tests u v p

variable {u : Ink Q} {v : Ink R} {u' : Ink Q'} {v' : Ink W}
    {i : CompleteLatticeHom Q Q'} {j : CompleteLatticeHom R W}

theorem Ink.pull (a : Ink.Agrees v v' j) {x : Point R} {y : Point W}
    (e : Ink.stone v x = Ink.stone v' y) : x = stonePull j.toBoundedLatticeHom y := by
  apply BoundedLatticeHom.ext
  intro z
  apply propext
  change x z ↔ y (j z)
  rw [← Ink.stone_mem v x,← Ink.stone_mem v' y,e,a z]

theorem Ink.coherent (a : Ink.Agrees u u' i) (b : Ink.Agrees v v' j)
    {p : Point R → Q → ℝ≥0∞} {q : Point W → Q' → ℝ≥0∞}
    (e : Ink.state u v p = Ink.state u' v' q)
    {r t} (hp : StrictName r p) (hq : StrictName t q) : Coherent i j p q :=
  Ink.coherent_tests a b e hp hq

variable {Γ : Type} [MeasurableSpace Γ] [CountablyGenerated Γ]

def Ink.pack (Γ : Type) [Countable Γ] : Ink (Γ → Label.{u}) :=
  Ink.make (size_countable label_size.le)

def Ink.random (μ : Measure Γ) [IsProbabilityMeasure μ] (u : Ink Q) :
    Ink (Extension μ Q) where
  toFun t := Ink.pack (Part Γ) (u ∘ cuts μ (present μ Q t))
  inj' := by
    intro x y h
    have e := (Ink.pack (Part Γ)).injective h
    have z : cuts μ (present μ Q x) = cuts μ (present μ Q y) :=
      funext fun k => u.injective (congrFun e k)
    apply (present μ Q).injective
    exact (decode_cuts μ _).symm.trans ((congrArg (decoded μ) z).trans (decode_cuts μ _))

theorem Ink.Agrees.random (a : Ink.Agrees u u' i) (μ : Measure Γ) [IsProbabilityMeasure μ] :
    Ink.Agrees (Ink.random μ u) (Ink.random μ u') (rebase μ i) := by
  intro x
  change Ink.pack (Part Γ) (u' ∘ cuts μ (present μ Q' (rebase μ i x))) =
    Ink.pack (Part Γ) (u ∘ cuts μ (present μ Q x))
  congr 1
  funext k
  rw [Function.comp_apply,Function.comp_apply,rebase_eq,lift_cuts,a _]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
