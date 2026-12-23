import Formalizations.UniversalNull.BridgeBase

/-! Every path out of a distinguished intermediate base, including a
path entering a descendant. The factor hypothesis can be checked once
at that base without assuming an absolute state on the factor. -/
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

variable {X : Type u} [CompleteBooleanAlgebra X]
    {b : DiagramBase D R} {c : DiagramBase D' W} {d : DiagramBase D'' X}
    {m : DiagramMap D D'} {n : DiagramMap D' D''}
    {u : Endpoint R W} {v : Endpoint W X}

theorem DiagramMap.OverBase.trans (p : m.OverBase b c u) (q : n.OverBase c d v) :
    (m.thenMap n).OverBase b d (u.thenMap v) :=
  ⟨p.main.trans q.main,fun e => (p.ends e).trans (q.ends e)⟩

theorem DiagramMap.OverBase.strict (p : m.OverBase b c u) (t : b.Strict) : c.Strict :=
  ⟨Endpoint.lift_strict p.main t.main,fun e => Endpoint.lift_strict (p.ends e) (t.ends e)⟩

variable (b) {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ]

theorem DiagramBase.random_end (e : I) :
    (b.random γ).a e = (b.a e).random γ := by
  simp only [DiagramBase.a,DiagramBase.y,Endpoint.random_then]
  rfl

theorem DiagramBase.random_over (g : D.Good) :
    (D.randomMap γ g).OverBase b (b.random γ) (Endpoint.enter γ R) where
  main := b.start.random_square γ
  ends e := by rw [b.random_end]; exact (b.a e).random_square γ

theorem Diagram.random_extends (g : D.Good) : (D.randomMap γ g).Extends :=
  ⟨Endpoint.enter_strict _ _,fun _ => Endpoint.enter_strict _ _⟩

variable (j : Endpoint X R) (w : Endpoint X W)

theorem Endpoint.factor_above (p : (w.leftAt j).Strict) (x : Endpoint R Q) :
    (w.leftAt (j.thenMap x)).Strict :=
  enlarge_factor (w.colsAt j) (w.colsAt (j.thenMap x)) j.inj (j.thenMap x).inj
    x.map (fun _ => rfl) (Classical.choice p)

theorem DiagramBase.factor_above (p : (w.leftAt j).Strict) : (b.change j).Factor w where
  main := Endpoint.factor_above j w p b.start
  ends i := Endpoint.factor_above j w p (b.a i)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
