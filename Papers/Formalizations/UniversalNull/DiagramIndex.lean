import Formalizations.UniversalNull.RouteMap

/-! Equal presentations and identity arrows between them. Rewriting
a presentation does not change the chosen map on the top algebra. -/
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

theorem RouteMap.ext {e f : RouteMap G F} (a : ∀ i, e.atMark i = f.atMark i)
    (b : ∀ i t, HEq (e.items i t) (f.items i t)) : e = f := by
  obtain ⟨k,v,h,i,j⟩ := e
  obtain ⟨l,w,p,q,r⟩ := f
  change ∀ i, k i = l i at a
  obtain rfl := funext a
  have x : v = w := funext fun i => funext fun t => eq_of_heq (b i t)
  subst w
  rfl

theorem Diagram.ext {D V : Diagram s G Q}
    (c : ∀ i, D.cut i = V.cut i) (t : ∀ i p, HEq (D.top i p) (V.top i p))
    (a : ∀ e i p, HEq (D.path e i p) (V.path e i p))
    (l : ∀ i j p, HEq (D.leg i j p) (V.leg i j p)) : D = V := by
  obtain ⟨u,m,h,k,_,_,_⟩ := D
  obtain ⟨v,n,r,f,_,_,_⟩ := V
  change ∀ i, u i = v i at c
  obtain rfl := funext c
  have q : m = n := funext fun i => funext fun p => eq_of_heq (t i p)
  have w : h = r := funext fun e => funext fun i => funext fun p => eq_of_heq (a e i p)
  have y : k = f := funext fun i => funext fun j => funext fun p => eq_of_heq (l i j p)
  subst n; subst r; subst f; rfl

theorem DiagramMap.exists_out {T : Diagram s G Q'} (m : DiagramMap D D') (e : D' = T) :
    ∃ k : DiagramMap D T, k.out = m.out := by
  subst T; exact ⟨m,rfl⟩

theorem DiagramMap.from_eq {T : Diagram s G Q} (m : DiagramMap D D') (e : D = T) :
    ∃ k : DiagramMap T D', k.out = m.out := by
  subst T; exact ⟨m,rfl⟩

theorem DiagramMap.then_along {V : Diagram s F Q'} {e : RouteMap G F}
    {f : RouteMap F H} (m : DiagramMap D (V.along e)) (n : DiagramMap V (Z.along f)) :
    ∃ k : DiagramMap D (Z.along (e.thenMap f)), k.out = m.out.thenMap n.out :=
  ⟨m.thenMap (n.along e),rfl⟩

def DiagramMap.compAlong {V : Diagram s F Q'} {e : RouteMap G F}
    {f : RouteMap F H} (m : DiagramMap D (V.along e)) (n : DiagramMap V (Z.along f)) :
    DiagramMap D (Z.along (e.thenMap f)) := m.thenMap (n.along e)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
