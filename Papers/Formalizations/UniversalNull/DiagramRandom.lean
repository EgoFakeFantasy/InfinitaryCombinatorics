import Formalizations.UniversalNull.MarkedDiagram

/-! One common random input across the whole incidence diagram, with
the input fixed under all old actions. -/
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

variable (D : Diagram s G Q) {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (γ : Measure Ω) [IsProbabilityMeasure γ]

def Diagram.random : Diagram s G (Extension γ Q) where
  cut i := (D.cut i).random γ
  top i p := (D.top i p).random γ
  path e i p := (D.path e i p).random γ
  leg i j p := (D.leg i j p).random γ
  self i := by rw [D.self]; rfl
  top_eq i j p a b := by
    simpa only [Endpoint.random_then] using!
      congrArg (Endpoint.random γ) (D.top_eq i j p a b)
  path_eq e i j p a b := by
    simpa only [Endpoint.random_then] using!
      congrArg (Endpoint.random γ) (D.path_eq e i j p a b)

def Diagram.randomMap (h : D.Good) : DiagramMap D (D.random γ) where
  out := Endpoint.enter γ Q
  mark i := (D.cut i).randomMap γ
  main i p := (D.top i p).random_square γ
  seen e i p := (D.path e i p).random_square γ
  root := absolute_of_over h.charged (extend_inj γ) (fullProbability γ Q)
  ends i := absolute_of_over (h.terminal i) (extend_inj γ) (fullProbability γ _)

variable {D}

theorem Diagram.Good.random (h : D.Good) : (D.random γ).Good where
  charged := h.charged.extend (fullProbability γ Q)
  terminal i := (h.terminal i).extend (fullProbability γ _)
  size := size_extension γ h.size
  small i := (h.small i).random γ
  main i p := (h.main i p).random γ
  seen e i p := (h.seen e i p).random γ

structure DiagramBase (D : Diagram s G Q) (R : Type u) [CompleteBooleanAlgebra R] where
  start : Endpoint R Q
  enter : ∀ i, Endpoint R (D.cut i).X
  main : ∀ i p, (enter i).thenMap ((D.cut i).low.thenMap (D.top i p)) = start
  seen : ∀ e i p, (enter i).thenMap ((D.cut i).low.thenMap (D.path e i p)) =
    (enter e).thenMap ((D.cut e).low.thenMap (D.cut e).turn)

variable (b : DiagramBase D R)

def DiagramBase.y (i) := (b.enter i).thenMap (D.cut i).low
def DiagramBase.a (i) := (b.y i).thenMap (D.cut i).turn

theorem DiagramBase.leg (i j) (p : G.prior i j) :
    (b.y i).thenMap (D.leg i j p) = b.enter j := by
  have m := b.seen j i (G.past p)
  rw [← D.path_eq j i j p (G.past p) (G.self j),D.self] at m
  exact Endpoint.cancel (k := (D.cut j).low.thenMap (D.cut j).turn) m

def DiagramBase.random : DiagramBase (D.random γ) (Extension γ R) where
  start := b.start.random γ
  enter i := (b.enter i).random γ
  main i p := by simpa only [Endpoint.random_then] using! congrArg (Endpoint.random γ) (b.main i p)
  seen e i p := by simpa only [Endpoint.random_then] using! congrArg (Endpoint.random γ) (b.seen e i p)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
