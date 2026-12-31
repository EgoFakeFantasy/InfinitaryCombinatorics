import Formalizations.UniversalNull.PlantedSample
import Formalizations.UniversalNull.RouteMap
import Formalizations.UniversalNull.PrefixPetal

/-! A condition whose entire top is already named below the petal
maps to the prefix enlarged by the sharp copy. Shrink the actual
copied arrow rather than postulating a probability over the gap. -/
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

variable {J : Type u} {F : Routes J} (E : Diagram s (F.stack G) Q)
    {i : I} (h : G.First i)

variable (g : E.Good)

def DiagramMap.lowerTarget {V : Diagram s G Q'} (j : Endpoint Q' R)
    (m : DiagramMap D (V.raiseTop j)) (a : Endpoint Q Q') (eq : a.thenMap j = m.out) :
    DiagramMap D V where
  out := a
  mark := m.mark
  main i p := PathSquare.shrink (m.main i p) j.inj rfl (congrArg Endpoint.map eq)
  seen := m.seen
  root := PathSquare.shrink m.root j.inj (CompleteLatticeHom.ext (seed_nat j.map))
    (congrArg Endpoint.map eq)
  ends := m.ends

def Diagram.upperGap (i : I) := (E.gap i).raiseTop (E.later.cut i).low

def Diagram.birth (g : E.Good) :=
  E.afterGap ((E.later.sharp h).plantedBase (E.later.copy_strict h (g.pull Sum.inr)))

theorem Diagram.birth_good (g : E.Good) : (E.birth h g).Good :=
  let b := E.later.sharp h
  let q := E.later.copy_strict h (g.pull Sum.inr)
  E.after_gap_good g (b.plantedBase q) (b.planted_good q (E.later.copy_size h (g.pull Sum.inr)))
    (b.planted_strict q)

variable {K : Type u} {H : Routes K} {U : Diagram s H R} (f : RouteMap H F)
    (m : DiagramMap U (E.earlier.along f)) (a : Endpoint R (E.later.cut i).X)
    (eq : a.thenMap (E.later.firstBase h).start = m.out)

def Diagram.coreArrow : DiagramMap U ((E.upperGap i).along f) :=
  let k := (E.copiedMap h g).pull Sum.inl
  let z := E.later.copy_fixes h (g.pull Sum.inr)
  let b := E.later.sharp h
  DiagramMap.lowerTarget b.start (m.thenMap (k.along f)) (a.thenMap (E.later.cut i).low)
    ((congrArg a.thenMap z.top.symm).trans (congrArg (fun t => t.thenMap k.out) eq))

def Diagram.birthArrow : DiagramMap U ((E.birth h g).earlier.along f) :=
  (E.coreArrow h g f m a eq).raiseTarget (E.later.bud h (g.pull Sum.inr)).low
    ((E.later.sharp h).plant_low (E.later.copy_strict h (g.pull Sum.inr)))

theorem Diagram.birth_image (g : E.Good) (f : RouteMap H F) (m : DiagramMap U (E.earlier.along f))
    (a : Endpoint R (E.later.cut i).X) (eq : a.thenMap (E.later.firstBase h).start = m.out) :
    (E.birthArrow h g f m a eq).out =
      a.thenMap ((E.later.cut i).low.thenMap (E.later.bud h (g.pull Sum.inr)).low) := rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
