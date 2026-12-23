import Formalizations.UniversalNull.StackBase

/-! Pair two petals over a strict common base. Each map fixes the base
in all retained marks. The top is the actual completed relative product,
with the first petal on its right and the second one on its left. -/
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

variable {J : Type u} {F : Routes J} {V : Diagram s F Q'}
    (b : DiagramBase D R) (t : DiagramBase V R)

def DiagramBase.combine : Diagram s (G.stack F) (b.start.joined t.start) :=
  D.stack (t.right b.start)

def DiagramBase.common : DiagramBase (b.combine t) R :=
  (t.right b.start).stack b

theorem DiagramBase.combined_good (p : b.Strict) (q : t.Strict)
    (g : D.Good) (h : V.Good) : (b.combine t).Good :=
  D.stack_good _ g (t.product_good b.start h (t.factor_of_strict _ p.main) g.size)
    (t.right_strict _ q)

theorem DiagramBase.common_strict (p : b.Strict) (q : t.Strict) :
    (b.common t).Strict :=
  (t.right b.start).stack_strict b p (t.right_strict _ q)

def DiagramBase.firstMap (q : t.Strict) (g : D.Good) :
    DiagramMap D ((b.combine t).pull Sum.inl) :=
  D.stackLeft _ g (t.right_strict _ q)

def DiagramBase.secondMap (p : b.Strict) (h : V.Good) :
    DiagramMap V ((b.combine t).pull Sum.inr) :=
  t.productMap b.start h (t.factor_of_strict _ p.main)

def DiagramBase.pull (b : DiagramBase D R) (f : J → I) : DiagramBase (D.pull f) R where
  start := b.start
  enter i := b.enter (f i)
  main i := b.main (f i)
  seen e i := b.seen (f e) (f i)

theorem DiagramBase.first_fixes (q : t.Strict) (g : D.Good) :
    (b.firstMap t q g).Fixes b ((b.common t).pull Sum.inl) :=
  ⟨rfl,fun _ => rfl⟩

theorem DiagramBase.second_fixes (p : b.Strict) (h : V.Good) :
    (b.secondMap t p h).Fixes t ((b.common t).pull Sum.inr) :=
  ⟨b.start.meetAt t.start,fun i => b.start.meetAt (t.enter i)⟩

theorem DiagramBase.first_extends (q : t.Strict) (g : D.Good) :
    (b.firstMap t q g).Extends where
  top := b.start.rightAt_strict t.start q.main
  ends _ := Endpoint.strict_id _

theorem DiagramBase.second_extends (p : b.Strict) (h : V.Good) :
    (b.secondMap t p h).Extends where
  top := b.start.leftAt_strict t.start p.main
  ends i := b.start.leftAt_strict (t.a i) p.main

theorem DiagramBase.agree (p : b.Strict) (q : t.Strict)
    (g : D.Good) (h : V.Good) :
    b.start.thenMap (b.firstMap t q g).out = t.start.thenMap (b.secondMap t p h).out :=
  (b.start.meetAt t.start).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
