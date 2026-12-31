import Formalizations.UniversalNull.PlacedArrow

/-! Membership in a lower cut as seen from the whole top. This is
the property of a tag needed for promises. -/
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

def Diagram.below (D : Diagram s G Q) (i) (p : G.main i) : Endpoint (D.cut i).X Q :=
  (D.cut i).low.thenMap (D.top i p)

def Diagram.Low (D : Diagram s G Q) (i) (p : G.main i) := range (D.below i p).map

theorem DiagramBase.start_low (b : DiagramBase D R) (i) (p : G.main i) (x : R) :
    b.start.map x ∈ D.Low i p :=
  ⟨(b.enter i).map x,congrArg (fun k => k.map x) (b.main i p)⟩

theorem DiagramMap.below (m : DiagramMap D D') (i) (p : G.main i) :
    (D.below i p).thenMap m.out = (m.mark i).x.thenMap (D'.below i p) :=
  (congrArg (D.cut i).low.thenMap (show (D.top i p).thenMap m.out =
    (m.mark i).y.thenMap (D'.top i p) from Endpoint.ext (m.main i p).comm)).trans
      (congrArg (fun q => q.thenMap (D'.top i p)) (m.mark i).lower)

theorem Diagram.Placed.low {e : RouteMap G F} {w : Endpoint Q Q'}
    (m : D.Placed V' e w) (i) (p : G.main i) {x} (h : x ∈ D.Low i p) :
    w.map x ∈ V'.Low (e.atMark i) (e.main i p) := by
  obtain ⟨a,rfl⟩ := m
  obtain ⟨z,rfl⟩ := h
  exact ⟨(a.mark i).x.map z,(congrArg (fun f => f.map z) (a.below i p)).symm⟩

theorem Diagram.Low.mono (D : Diagram s G Q) {i j} (p : G.main i)
    (q : G.main j) (a : G.prior i j) : D.Low i p ⊆ D.Low j q := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(D.leg i j a).map ((D.cut i).lower x),
    congrArg (fun f => f.map ((D.cut i).lower x)) (D.top_eq i j a p q)⟩

theorem Diagram.Low.above (D : Diagram s G Q) {i j} (p : G.main i)
    (q : G.main j) (a : G.prior i j) (x : (D.cut i).Y) : (D.top i p).map x ∈ D.Low j q :=
  ⟨(D.leg i j a).map x,congrArg (fun f => f.map x) (D.top_eq i j a p q)⟩

theorem Diagram.stack_low {B : Diagram s F Q'} (D : Diagram s G Q)
    (b : DiagramBase B Q) (j) (p : F.main j) (x : Q) :
    b.start.map x ∈ (D.stack b).Low (.inr j) p :=
  b.start_low j p x

theorem Diagram.keep_low {B : Diagram s F Q'} (D : Diagram s G Q)
    (b : DiagramBase B Q) (i) (p : G.main i) {x} (a : x ∈ D.Low i p) :
    b.start.map x ∈ (D.stack b).Low (.inl i) p := by
  obtain ⟨z,rfl⟩ := a
  exact ⟨z,rfl⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
