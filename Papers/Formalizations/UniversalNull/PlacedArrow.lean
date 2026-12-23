import Formalizations.UniversalNull.IndexedStack

/-! Placement in a larger diagram with a prescribed top map.
The definition keeps the witnessing arrows available when needed
for a continuous construction. -/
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

variable {J K : Type u} {F : Routes J} {H : Routes K}
    {V : Diagram s F Q} {V' : Diagram s F Q'} {Z : Diagram s H Q''}

def Diagram.Placed (D : Diagram s G Q) (V : Diagram s F Q')
    (e : RouteMap G F) (j : Endpoint Q Q') : Prop :=
  ∃ m : DiagramMap D (V.along e), m.out = j

variable {e : RouteMap G F} {f : RouteMap F H}
    {j : Endpoint Q Q'} {k : Endpoint Q' Q''}

theorem Diagram.Placed.trans (p : D.Placed V' e j) (q : V'.Placed Z f k) :
    D.Placed Z (e.thenMap f) (j.thenMap k) := by
  obtain ⟨m,rfl⟩ := p
  obtain ⟨n,rfl⟩ := q
  exact ⟨m.thenMap (n.along e),rfl⟩

theorem Diagram.Placed.self (h : D.Good) :
    D.Placed D (RouteMap.ident G) (Endpoint.ident _) :=
  ⟨DiagramMap.ident D h,rfl⟩

theorem Diagram.Placed.along {w : Endpoint Q Q''}
    (p : V.Placed Z f w) (e : RouteMap G F) :
    (V.along e).Placed Z (e.thenMap f) w := by
  obtain ⟨m,h⟩ := p
  exact ⟨m.along e,h⟩

theorem Diagram.Placed.equal (h : D.Good) (e : RouteMap G F) (a : D = V.along e) :
    D.Placed V e (Endpoint.ident _) :=
  (DiagramMap.ident D h).exists_out a

theorem Diagram.Placed.pull {ι : Type u} (h : D.Good) (f : ι → I) :
    (D.pull f).Placed D (G.restriction f) (Endpoint.ident _) :=
  ⟨DiagramMap.ident _ (h.pull f),rfl⟩

theorem Diagram.Placed.arrow {D₀ : Diagram s G Q'} (m : DiagramMap D D₀)
    (a : V'.along e = D₀) : D.Placed V' e m.out :=
  m.exists_out a.symm

theorem Diagram.Placed.prepend {P : Diagram s H R} {b : DiagramBase D R}
    {c : DiagramBase V' R} {m : DiagramMap D (V'.along e)} (k : m.Fixes b (c.along e))
    (t : m.Extends) (h : P.Good) :
    (P.stack b).Placed (P.stack c) ((RouteMap.ident H).stack e) m.out :=
  Diagram.Placed.arrow (m.prepend k t h) (Diagram.stack_along c (RouteMap.ident H) e P)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
