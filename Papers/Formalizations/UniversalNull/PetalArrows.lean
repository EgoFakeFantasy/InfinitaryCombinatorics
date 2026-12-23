import Formalizations.UniversalNull.CombinePetals
import Formalizations.UniversalNull.PetalBase

/-! Moving a whole suffix, keeping specified lower data. In the
copy operation the base for the two enlarged suffixes is the same
copy of the first upper algebra. -/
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

variable (b : DiagramBase D R) (w : Endpoint R W)

theorem DiagramBase.product_fixes (g : D.Good) (p : b.Factor w) :
    (b.productMap w g p).Fixes b ((b.right w).change w) :=
  ⟨w.meetAt b.start,fun i => w.meetAt (b.enter i)⟩

theorem DiagramBase.product_extends (g : D.Good) (p : b.Factor w) :
    (b.productMap w g p).Extends := ⟨p.main,p.ends⟩

theorem DiagramMap.Fixes.trans {r : DiagramBase D R} {t : DiagramBase D' R}
    {u : DiagramBase D'' R} {m : DiagramMap D D'} {n : DiagramMap D' D''}
    (h : m.Fixes r t) (k : n.Fixes t u) : (m.thenMap n).Fixes r u :=
  ⟨(congrArg (fun z => z.thenMap n.out) h.top).trans k.top,fun i =>
    (congrArg (fun z => z.thenMap (n.mark i).x) (h.mark i)).trans (k.mark i)⟩

theorem DiagramMap.Fixes.change {r : DiagramBase D R} {t : DiagramBase D' R}
    {m : DiagramMap D D'} (h : m.Fixes r t) (f : Endpoint W R) :
    m.Fixes (r.change f) (t.change f) :=
  ⟨congrArg f.thenMap h.top,fun i => congrArg f.thenMap (h.mark i)⟩

theorem DiagramMap.Extends.trans {m : DiagramMap D D'} {n : DiagramMap D' D''}
    (h : m.Extends) (k : n.Extends) : (m.thenMap n).Extends :=
  ⟨h.top.trans k.top,fun i => (h.ends i).trans (k.ends i)⟩

variable (D : Diagram s G Q) {i : I} (h : G.First i) (g : D.Good)

abbrev Diagram.sharp := (D.firstBase h).right (D.cut i).low

theorem Diagram.copy_fixes :
    (D.copyMap h g).Fixes (D.firstBase h) ((D.sharp h).change (D.cut i).low) :=
  (D.firstBase h).product_fixes (D.cut i).low g (D.copy_factor h g)

theorem Diagram.copy_extends : (D.copyMap h g).Extends :=
  (D.firstBase h).product_extends (D.cut i).low g (D.copy_factor h g)

def Diagram.twinLeft (g : D.Good) : DiagramMap D (((D.sharp h).combine (D.sharp h)).pull Sum.inl) :=
  (D.copyMap h g).thenMap ((D.sharp h).firstMap _ (D.copy_strict h g) (D.copy_size h g))

def Diagram.twinRight (g : D.Good) : DiagramMap D (((D.sharp h).combine (D.sharp h)).pull Sum.inr) :=
  (D.copyMap h g).thenMap ((D.sharp h).secondMap _ (D.copy_strict h g) (D.copy_size h g))

theorem Diagram.twins_agree :
    (D.firstBase h).start.thenMap (D.twinLeft h g).out =
      (D.firstBase h).start.thenMap (D.twinRight h g).out := by
  let t := D.sharp h
  have e := D.copy_fixes h g
  have a := e.trans ((t.first_fixes t (D.copy_strict h g) (D.copy_size h g)).change (D.cut i).low)
  have b := e.trans ((t.second_fixes t (D.copy_strict h g) (D.copy_size h g)).change (D.cut i).low)
  exact a.top.trans b.top.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
