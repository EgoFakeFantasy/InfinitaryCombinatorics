import Formalizations.UniversalNull.PrefixPetal
import Formalizations.UniversalNull.PlacedInsertion

/-! Two separated copies with a whole prefix, placed in a single
diagram. Both embeddings retain the original prefix data, even in
the case of a nontrivial gap. -/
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

def Diagram.twins :=
  E.afterGap ((E.later.sharp h).common (E.later.sharp h))

include g in
theorem Diagram.twins_good : (E.twins h).Good := by
  let d := E.later
  let a := d.sharp h
  have t := d.copy_strict h (g.pull Sum.inr)
  have k := d.copy_size h (g.pull Sum.inr)
  exact E.after_gap_good g (a.common a) (a.combined_good a t t k k) (a.common_strict a t t)

theorem Diagram.twin_first (D : Diagram s G Q) (k : D.Good) :
    (D.twinLeft h k).Fixes (D.firstBase h)
      ((((D.sharp h).common (D.sharp h)).pull Sum.inl).change (D.cut i).low) ∧
      (D.twinLeft h k).Extends := by
  let b := D.sharp h
  have t := D.copy_strict h k
  have p := D.copy_size h k
  exact ⟨(D.copy_fixes h k).trans ((b.first_fixes b t p).change _),
    (D.copy_extends h k).trans (b.first_extends b t p)⟩

theorem Diagram.twin_second (D : Diagram s G Q) (k : D.Good) :
    (D.twinRight h k).Fixes (D.firstBase h)
      ((((D.sharp h).common (D.sharp h)).pull Sum.inr).change (D.cut i).low) ∧
      (D.twinRight h k).Extends := by
  let b := D.sharp h
  have t := D.copy_strict h k
  have p := D.copy_size h k
  exact ⟨(D.copy_fixes h k).trans ((b.second_fixes b t p).change _),
    (D.copy_extends h k).trans (b.second_extends b t p)⟩

theorem Diagram.place_left (g : E.Good) :
    E.Placed (E.twins h) (F.keepBefore G G) (E.later.twinLeft h (g.pull Sum.inr)).out := by
  let b := E.later.sharp h
  have a := E.later.twin_first h (g.pull Sum.inr)
  let m := E.afterGapMap h ((b.common b).pull Sum.inl) g
    (E.later.twinLeft h (g.pull Sum.inr)) a.1 a.2
  exact Diagram.Placed.arrow m (Diagram.stack_sub
    ((b.common b).change (E.later.cut i).low) (E.gap i) Sum.inl)

theorem Diagram.place_right (g : E.Good) :
    E.Placed (E.twins h) (F.keepAfter G G) (E.later.twinRight h (g.pull Sum.inr)).out := by
  let b := E.later.sharp h
  have a := E.later.twin_second h (g.pull Sum.inr)
  let m := E.afterGapMap h ((b.common b).pull Sum.inr) g
    (E.later.twinRight h (g.pull Sum.inr)) a.1 a.2
  exact Diagram.Placed.arrow m (Diagram.stack_sub
    ((b.common b).change (E.later.cut i).low) (E.gap i) Sum.inr)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
