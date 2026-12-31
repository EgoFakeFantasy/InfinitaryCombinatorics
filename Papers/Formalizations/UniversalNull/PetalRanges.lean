import Formalizations.UniversalNull.CutRange
import Formalizations.UniversalNull.JoinedTwins

/-! Across two petals, all tags from the first are below every
outer mark of the second. A common low tag has exactly one image.
The analogous facts hold for the old and inserted occurrences. -/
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

theorem Diagram.twins_common {x} (p : x ∈ E.Low (.inr i) h.main) :
    (E.later.twinLeft h (g.pull Sum.inr)).out.map x =
      (E.later.twinRight h (g.pull Sum.inr)).out.map x := by
  obtain ⟨r,rfl⟩ := p
  exact congrArg (fun k => k.map r) (E.later.twins_agree h (g.pull Sum.inr))

theorem Diagram.twins_below (j) (p : G.main j) (x : Q) :
    (E.later.twinLeft h (g.pull Sum.inr)).out.map x ∈
      (E.twins h).Low (.inr (.inr j)) p :=
  let b := E.later.sharp h
  (b.right b.start).start_low j p ((E.later.copyMap h (g.pull Sum.inr)).out.map x)

variable {L O : Type u} {M : Routes L} {H : Routes O} {N : Type u}
    (V : Diagram s (M.stack ((G.wrap N).stack H)) Q') [IsEmpty N] (k : V.Good)

theorem Diagram.insert_before (j) (p : G.main j) {x}
    (a : x ∈ V.Low (.inr (.inl none)) True.intro) :
    (V.wholeOld k).out.map x ∈ V.completeInsert.Low (.inr (.inl j)) p := by
  obtain ⟨z,rfl⟩ := a
  have t := congrArg (fun e => e.map z) (V.whole_agree k)
  have u : (V.wholeChild k).out.map (V.replaceBase.start.map z) ∈
      V.completeInsert.Low (.inr (.inl j)) p :=
    Diagram.keep_low V.later.front.child V.later.middle j p (V.replaceBase.start_low j p z)
  exact t.symm ▸ u

theorem Diagram.insert_after (j) (p : ((G.wrap N).stack H).main j)
    (x : V.later.focus.A Unit) :
    (V.wholeChild k).out.map x ∈ V.completeInsert.Low (.inr (.inr j)) p :=
  V.later.middle.start_low j p x


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
