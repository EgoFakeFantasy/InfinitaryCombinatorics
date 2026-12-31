import Formalizations.UniversalNull.WrapMark
import Formalizations.UniversalNull.DiagramTop

/-! The child diagram is recovered from the same incidence data even
after arbitrary later arrows. The top of this diagram is the actual
algebra of a single pin. -/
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

variable {L : Type u} (D : Diagram s (G.wrap L) Q)

def Diagram.child : Diagram s G ((D.cut none).A Unit) where
  cut i := D.cut (some i)
  top i := D.path none (some i)
  path e i := D.path (some e) (some i)
  leg i j := D.leg (some i) (some j)
  self i := D.self (some i)
  top_eq i j := D.path_eq none (some i) (some j)
  path_eq e i j := D.path_eq (some e) (some i) (some j)

def Diagram.childBase : DiagramBase D.child (D.cut none).Y where
  start := (D.cut none).turn
  enter i := D.leg none (some i) True.intro
  main i p := (D.path_eq none none (some i) True.intro True.intro p).trans (D.self none)
  seen e i p := by
    have a := D.path_eq (some e) none (some i) True.intro True.intro p
    have z := D.path_eq (some e) none (some e) True.intro True.intro ((G.wrap L).self _)
    rw [D.self] at z
    exact a.trans z.symm

theorem Diagram.child_end (e) : D.childBase.a e = D.path (some e) none True.intro := by
  have z := D.path_eq (some e) none (some e) True.intro True.intro ((G.wrap L).self _)
  rw [D.self] at z
  exact z

theorem Diagram.child_good (g : D.Good) : D.child.Good where
  charged := g.terminal none
  terminal i := g.terminal (some i)
  size := (g.small none).2 Unit
  small i := g.small (some i)
  main i p := g.seen none (some i) p
  seen e i p := g.seen (some e) (some i) p

theorem Diagram.child_strict (g : D.Good) : D.childBase.Strict where
  main := (D.cut none).turn_strict
  ends e := by rw [D.child_end]; exact g.seen _ _ _

variable {D} {V : Diagram s (G.wrap L) Q'}

def DiagramMap.child (m : DiagramMap D V) : DiagramMap D.child V.child where
  out := (m.mark none).a
  mark i := m.mark (some i)
  main i := m.seen none (some i)
  seen e i := m.seen (some e) (some i)
  root := m.ends none
  ends i := m.ends (some i)

theorem DiagramMap.child_end (m : DiagramMap D V) (e) :
    (D.childBase.a e).Lifts (V.childBase.a e) (m.mark none).y (m.child.mark e).a := by
  rw [D.child_end,V.child_end]
  exact m.seen (some e) none True.intro

def DiagramMap.raiseTarget {D' : Diagram s G Q} {V' : Diagram s G Q'}
    (m : DiagramMap D' V') (j : Endpoint Q' W) (p : j.Strict) :
    DiagramMap D' (V'.raiseTop j) where
  out := m.out.thenMap j
  mark := m.mark
  main i a := (m.main i a).enlarge j.inj (Classical.choice p)
  seen := m.seen
  root := by
    obtain ⟨q⟩ := p
    exact m.root.trans (PathSquare.keep m.root.tgt j.inj q (seed_nat j.map))
  ends := m.ends

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
