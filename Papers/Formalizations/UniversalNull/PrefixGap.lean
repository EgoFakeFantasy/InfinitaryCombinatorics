import Formalizations.UniversalNull.DiagramStack
import Formalizations.UniversalNull.PetalBase

/-! The first mark of a nonempty petal exposes the whole earlier
diagram at its lower endpoint. A lower cut need not have a strictly
positive state on the algebra immediately above it. -/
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


def Diagram.earlier : Diagram s F Q := E.pull Sum.inl
def Diagram.later : Diagram s G Q := E.pull Sum.inr

theorem Diagram.gap_main (j) (p : F.main j) (h : G.First i) :
    (E.leg (.inl j) (.inr i) p).thenMap
      ((E.later.cut i).low.thenMap (E.later.top i h.main)) = E.earlier.top j p :=
  E.top_eq (.inl j) (.inr i) p p h.main

def Diagram.gap (i : I) : Diagram s F (E.later.cut i).X where
  cut := E.earlier.cut
  top j p := E.leg (.inl j) (.inr i) p
  path := E.earlier.path
  leg := E.earlier.leg
  self := E.earlier.self
  top_eq j k p a b := by
    let e := (E.later.cut i).low.thenMap (E.later.cut i).turn
    have t (j) (a : F.main j) :
        (E.leg (.inl j) (.inr i) a).thenMap e = E.path (.inr i) (.inl j) a := by
      have l := E.path_eq (.inr i) (.inl j) (.inr i) a a ((F.stack G).self _)
      rw [E.self] at l
      exact l
    apply Endpoint.cancel (k := e)
    exact ((congrArg (fun z => (E.earlier.leg j k p).thenMap
        ((E.earlier.cut k).low.thenMap z)) (t k b)).trans
      (E.path_eq (.inr i) (.inl j) (.inl k) p a b)).trans (t j a).symm
  path_eq := E.earlier.path_eq

theorem Diagram.gap_good (i : I) (g : E.Good) : (E.gap i).Good where
  charged := (g.upper (.inr i)).restrict _ (E.later.cut i).low.inj
  terminal j := g.terminal (.inl j)
  size := (g.small (.inr i)).lower
  small j := g.small (.inl j)
  main j p := Endpoint.Strict.below (g.cross (.inl j) (.inr i) p)
  seen e j p := g.seen (.inl e) (.inl j) p

variable (b : DiagramBase E.later (E.later.cut i).X) (id : b.enter i = Endpoint.ident _)
include id h

theorem Diagram.gap_top (j) (p : F.main j) :
    ((E.gap i).top j p).thenMap b.start = E.earlier.top j p := by
  rw [← b.main i h.main,id]
  exact E.gap_main j p h

theorem Diagram.gap_end (e j) (p : F.main j) :
    ((E.gap i).top j p).thenMap (b.a e) = E.path (.inr e) (.inl j) p := by
  have l : (b.enter i).thenMap ((E.later.cut i).low.thenMap
      (E.later.path e i (h.seen e))) = b.a e := b.seen e i (h.seen e)
  rw [← l,id]
  exact E.path_eq (.inr e) (.inl j) (.inr i) p p (h.seen e)

def Diagram.toStack (h : G.First i) (id : b.enter i = Endpoint.ident _) (g : E.Good) : DiagramMap E ((E.gap i).stack b) where
  out := Endpoint.ident Q
  mark := by rintro (j|k); exact CutMap.ident _; exact CutMap.ident _
  main := by
    rintro (j|k) p
    · exact (show (E.earlier.top j p).Lifts (((E.gap i).top j p).thenMap b.start)
        (Endpoint.ident _) (Endpoint.ident _) from by
          rw [E.gap_top h b id j p]; exact (E.earlier.top j p).self)
    exact (E.later.top k p).self
  seen := by
    rintro (e|e) (j|k) p
    · exact (E.earlier.path e j p).self
    · exact False.elim p
    · exact (show (E.path (.inr e) (.inl j) p).Lifts
        (((E.gap i).top j p).thenMap (b.a e))
        (Endpoint.ident _) (Endpoint.ident _) from by
          rw [E.gap_end h b id e j p]; exact (E.path (.inr e) (.inl j) p).self)
    exact (E.later.path e k p).self
  root := PathSquare.ident g.charged.seed_inj
  ends := by
    rintro (j|k)
    · exact PathSquare.ident (g.terminal (.inl j)).seed_inj
    exact PathSquare.ident (g.terminal (.inr k)).seed_inj


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
