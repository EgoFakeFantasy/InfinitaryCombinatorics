import Formalizations.UniversalNull.PrefixBirth
import Formalizations.UniversalNull.RetainedChild

/-! The entire template, with its common prefix, has a map into
the replacement diagram. This also identifies its Boolean reading
with the sample at the actual newly installed mark. -/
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

def Diagram.templateBase (g : E.Good) :=
  let d := E.later
  let k := E.later.copy_strict h (g.pull Sum.inr)
  ((d.sharp h).nestBase k).change (d.bud h (g.pull Sum.inr)).low

def Diagram.template (g : E.Good) := E.afterGap (E.templateBase h g)

def Diagram.templateMap (g : E.Good) : DiagramMap E (E.template h g) :=
  E.afterGapMap h (E.templateBase h g) g (E.later.sproutMap h (g.pull Sum.inr))
    (E.later.sprout_fixes h (g.pull Sum.inr)) (E.later.sprout_extends h (g.pull Sum.inr))

theorem Diagram.template_prefix (j) (p : F.main j) :
    (E.template h g).top (.inl j) p = (E.birth h g).path (.inr none) (.inl j) p := by
  let k := E.later.copy_strict h (g.pull Sum.inr)
  let y := (E.later.sharp h).nest_eq k
  exact congrArg (fun u => ((E.gap i).top j p).thenMap
    ((E.later.cut i).low.thenMap ((E.later.bud h (g.pull Sum.inr)).low.thenMap u))) y

theorem Diagram.template_child (e j) (p : F.main j) :
    (E.template h g).path (.inr e) (.inl j) p =
      (E.birth h g).path (.inr (some e)) (.inl j) p := rfl

theorem Diagram.template_read (x : Q) :
    (E.birth h g).later.rootMark.frame.pinned Unit
      (E.later.budRead h (g.pull Sum.inr) x) = (E.templateMap h g).out.map x :=
  E.later.sprout_read h (g.pull Sum.inr) x

theorem Diagram.template_good : (E.template h g).Good :=
  let b := E.later.sharp h
  let k := E.later.copy_strict h (g.pull Sum.inr)
  E.after_gap_good g (E.templateBase h g)
    (b.nest_good k (E.later.copy_size h (g.pull Sum.inr)))
    ((b.nestBase k).change_strict _ (b.plant_low k) (b.nest_strict k))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
