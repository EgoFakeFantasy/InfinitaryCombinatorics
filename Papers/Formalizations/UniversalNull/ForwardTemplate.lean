import Formalizations.UniversalNull.TemplateBirth
import Formalizations.UniversalNull.ReplacementMap
import Formalizations.UniversalNull.IndexedStack

/-! Arbitrary extensions preserving the installed mark. Additional
old marks can intervene before it. The earlier template is carried
into the replacement diagram with those additional indices omitted. -/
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

variable {L O : Type u} {M : Routes L} {H : Routes O}
    {V : Diagram s (M.stack ((G.wrap (ULift.{u} Empty)).stack H)) Q'}
    (f : RouteMap F M)
    (m : DiagramMap (E.birth h g)
      (V.along (f.stack (RouteMap.inl (G.wrap (ULift.{u} Empty)) H))))

def Diagram.forward :
    DiagramMap (E.template h g) (V.replace.along (f.stack (RouteMap.ident G))) where
  out := (m.mark (.inr none)).a
  mark
    | .inl j => m.mark (.inl j)
    | .inr j => m.mark (.inr (some j))
  main := by
    rintro (j|j) p
    · exact Endpoint.transfer (E.template_prefix h g j p)
        (V.replace_main (f.atMark j) (f.main j p)) (m.seen (.inr none) (.inl j) p)
    exact m.seen (.inr none) (.inr (some j)) p
  seen := by
    rintro (e|e) (j|j) p
    · exact m.seen (.inl e) (.inl j) p
    · exact False.elim p
    · exact Endpoint.transfer (E.template_child h g e j p)
        (V.replace_end e (f.atMark j) (f.main j p))
        (m.seen (.inr (some e)) (.inl j) p)
    exact m.seen (.inr (some e)) (.inr (some j)) p
  root := m.ends (.inr none)
  ends := by
    rintro (j|j)
    · exact m.ends (.inl j)
    exact m.ends (.inr (some j))

def Diagram.recovered :
    DiagramMap E (V.replace.along (f.stack (RouteMap.ident G))) :=
  (E.templateMap h g).thenMap (E.forward h g f m)

theorem Diagram.recovered_read (x : Q) :
    (E.recovered h g f m).out.map x =
      (m.mark (.inr none)).arrow.pos Unit
        ((E.later.bud h (g.pull Sum.inr)).frame.pinned Unit
          (E.later.budRead h (g.pull Sum.inr) x)) :=
  congrArg (m.mark (.inr none)).a.map (E.template_read h g x).symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
