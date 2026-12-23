import Formalizations.UniversalNull.MarkedDiagram

/-! Select occurrences of marks without changing the outer endpoint.
This applies to initial segments and to copies carried by a larger
diagram, including all descendants selected by the index map. -/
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

variable {J : Type u}

def Routes.pull (G : Routes I) (f : J → I) : Routes J where
  items j := G.items (f j)
  main j := G.main (f j)
  seen j k := G.seen (f j) (f k)
  prior j k := G.prior (f j) (f k)
  self _ := G.self _
  past h := G.past h

def Diagram.pull (D : Diagram s G Q) (f : J → I) : Diagram s (G.pull f) Q where
  cut j := D.cut (f j)
  top j := D.top (f j)
  path e j := D.path (f e) (f j)
  leg j k := D.leg (f j) (f k)
  self _ := D.self _
  top_eq _ _ := D.top_eq _ _
  path_eq _ _ _ := D.path_eq _ _ _

theorem Diagram.Good.pull (h : D.Good) (f : J → I) : (D.pull f).Good :=
  ⟨h.charged,fun i => h.terminal (f i),h.size,fun i => h.small (f i),
    fun i => h.main (f i),fun e i => h.seen (f e) (f i)⟩

def DiagramMap.pull (m : DiagramMap D D') (f : J → I) :
    DiagramMap (D.pull f) (D'.pull f) :=
  ⟨m.out,fun i => m.mark (f i),fun i => m.main (f i),
    fun e i => m.seen (f e) (f i),m.root,fun i => m.ends (f i)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
