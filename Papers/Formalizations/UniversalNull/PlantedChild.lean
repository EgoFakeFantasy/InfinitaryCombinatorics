import Formalizations.UniversalNull.EmptyDiagram
import Formalizations.UniversalNull.GroveCopy
import Formalizations.UniversalNull.StackBase
import Formalizations.UniversalNull.ChildDiagram

/-! Install a sampling mark from a whole petal. The relative product
at the child's top is identified with the actual one-position algebra
by the isomorphism fixing the new ground and realizing the copied tree. -/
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

variable (b : DiagramBase D R) (t : b.Strict)

def DiagramBase.plant : CutMark s (ULift.{u} Empty) :=
  CutMark.install s b.start.map b.start.inj (Classical.choice t.main)

theorem DiagramBase.plant_low : (b.plant t).low.Strict :=
  grove_probability b.start.map b.start.inj (Classical.choice t.main)

theorem DiagramBase.plant_small (g : D.Good) : (b.plant t).Small :=
  CutMark.install_small s b.start.map b.start.inj (Classical.choice t.main) g.charged g.size

def DiagramBase.crown :
    Endpoint ((b.plant t).low.joined b.start) ((b.plant t).A Unit) :=
  let e := (groveCopy_product b.start.map b.start.inj
    ((b.plant t).low.colsAt b.start)).choose
  ⟨asComplete e,e.injective⟩

theorem DiagramBase.crown_strict : (b.crown t).Strict :=
  Over.of_bijective _ (groveCopy_product b.start.map b.start.inj
    ((b.plant t).low.colsAt b.start)).choose.bijective

def DiagramBase.nest := (b.product (b.plant t).low).raiseTop (b.crown t)

def DiagramBase.nestBase : DiagramBase (b.nest t) (b.plant t).Y :=
  (b.right (b.plant t).low).raiseTop (b.crown t)

theorem DiagramBase.nest_eq : (b.nestBase t).start = (b.plant t).turn :=
  Endpoint.ext (groveCopy_product b.start.map b.start.inj
    ((b.plant t).low.colsAt b.start)).choose_spec.2

theorem DiagramBase.nest_strict : (b.nestBase t).Strict :=
  (b.right (b.plant t).low).raise_strict (b.crown t)
    (b.right_strict _ t) (b.crown_strict t)

theorem DiagramBase.nest_good (g : D.Good) : (b.nest t).Good :=
  (b.product (b.plant t).low).raise_good (b.crown t)
    (b.product_good _ g (b.factor_of_strict _ (b.plant_low t)) (b.plant_small t g).1)
    (b.crown_strict t) ((b.plant_small t g).2 Unit)

def DiagramBase.nestMap (g : D.Good) : DiagramMap D (b.nest t) :=
  (b.productMap (b.plant t).low g (b.factor_of_strict _ (b.plant_low t))).raiseTarget
    (b.crown t) (b.crown_strict t)

theorem DiagramBase.nest_copy (g : D.Good) (x : Q) :
    (b.nestMap t g).out.map x = groveCopy b.start.map b.start.inj x :=
  (groveCopy_product b.start.map b.start.inj
    ((b.plant t).low.colsAt b.start)).choose_spec.1 x

theorem DiagramBase.nest_fixes (g : D.Good) :
    (b.nestMap t g).Fixes b ((b.nestBase t).change (b.plant t).low) :=
  ⟨congrArg (fun z => z.thenMap (b.crown t)) ((b.plant t).low.meetAt b.start),
    fun i => (b.plant t).low.meetAt (b.enter i)⟩

theorem DiagramBase.nest_extends (g : D.Good) : (b.nestMap t g).Extends :=
  ⟨((b.plant t).low.leftAt_strict b.start (b.plant_low t)).trans (b.crown_strict t),
    fun i => (b.plant t).low.leftAt_strict (b.a i) (b.plant_low t)⟩

def DiagramBase.planted := (b.plant t).wrap (b.nestBase t) (b.nest_eq t)

theorem DiagramBase.planted_good (g : D.Good) : (b.planted t).Good :=
  (b.plant t).wrap_good (b.nestBase t) (b.nest_eq t) (b.nest_good t g)
    (b.nest_strict t) (b.plant_small t g)

def DiagramBase.plantedBase : DiagramBase (b.planted t) R :=
  (b.plant t).beforeBase (b.nestBase t) (b.nest_eq t)

theorem DiagramBase.planted_strict : (b.plantedBase t).Strict :=
  (b.plant t).before_strict (b.nestBase t) (b.nest_eq t) (b.plant_low t) (b.nest_strict t)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
