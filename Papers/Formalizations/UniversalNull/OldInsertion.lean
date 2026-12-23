import Formalizations.UniversalNull.DiagramInsert

/-! Arrow of the old diagram. At the turning mark use the active
square itself. Every path entering the later diagram uses the same
base, including paths ending inside a later child. -/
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

variable {L J : Type u} {F : Routes J} (D : Diagram s ((G.wrap L).stack F) Q)
variable [IsEmpty L]

def Diagram.insertOld (g : D.Good) : DiagramMap D (D.insert.pull Sum.inr) where
  out := (D.focus.tailMap D.afterBase (D.rest_good g)).out
  mark
    | .inl none => D.focus.activateMap
    | .inl (some i) =>
        (D.focus.tailMap D.front.childBase (D.front.child_good (D.front_good g))).mark i
    | .inr i => (D.focus.tailMap D.afterBase (D.rest_good g)).mark i
  main := by
    rintro ((⟨⟩|i)|i) p
    · exact (D.focus.tail_over D.afterBase (D.rest_good g)).main
    · exact False.elim p
    exact (D.focus.tailMap D.afterBase (D.rest_good g)).main i p
  seen := by
    rintro ((⟨⟩|e)|e) ((⟨⟩|i)|i) p
    · have t := (D.front.retainedMap (D.front_good g)).seen none none True.intro
      have h : D.path (.inl none) (.inl none) p = D.focus.turn := D.self (.inl none)
      rw [h]
      exact t
    · exact (D.front.retainedMap (D.front_good g)).seen none (some i) p
    · exact False.elim p
    · have h : D.path (.inl (some e)) (.inl none) p = D.front.childBase.a e :=
        (D.front.child_end e).symm
      rw [h]
      exact (D.front.retainedMap (D.front_good g)).seen (some e) none True.intro
    · exact (D.front.retainedMap (D.front_good g)).seen (some e) (some i) p
    · exact False.elim p
    · rw [← D.after_end]
      exact (D.focus.tail_over D.afterBase (D.rest_good g)).ends e
    · exact False.elim p
    exact (D.focus.tailMap D.afterBase (D.rest_good g)).seen e i p
  root := (D.focus.tailMap D.afterBase (D.rest_good g)).root
  ends := by
    rintro ((⟨⟩|i)|i)
    · exact (D.front.retainedMap (D.front_good g)).ends none
    · exact (D.front.retainedMap (D.front_good g)).ends (some i)
    exact (D.focus.tailMap D.afterBase (D.rest_good g)).ends i

theorem Diagram.insertOld_extends (g : D.Good) : (D.insertOld g).Extends where
  top := (D.focus.tail_extends D.afterBase (D.rest_good g)).top
  ends := by
    rintro ((⟨⟩|i)|i)
    · exact (D.front.retained_extends (D.front_good g)).ends none
    · exact (D.front.retained_extends (D.front_good g)).ends (some i)
    exact (D.focus.tail_extends D.afterBase (D.rest_good g)).ends i

theorem Diagram.insertOld_image (g : D.Good) :
    (D.insertOld g).out.map = D.atTop.old D.focus.frame := rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
