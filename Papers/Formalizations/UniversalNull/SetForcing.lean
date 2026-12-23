import Formalizations.UniversalNull.CodedCompletion
import Formalizations.UniversalNull.SmallOrder
import Formalizations.UniversalNull.RenameSeparation

/-! One regular-open algebra of a forcing preorder in Type 0 suffices.
The index type is the ground power set of the natural numbers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

abbrev SetOrder := SmallIndex fairLaw
abbrev SetForcing : Type := CodedJoint fairLaw SetOrder
abbrev SetAlgebra : Type := Completion SetForcing

theorem indexed_before_coding : IndexedSeparation (Completion (Joint fairLaw SetOrder)) Label.{0} := by
  have room := room_of_cof (small_wide fairLaw).large
  refine ⟨?_,⟨oldNullFamily fairLaw SetOrder,oldNullFamily_null _ _,?_⟩,?_⟩
  · obtain ⟨p⟩ := Joint.nonempty fairLaw room
    exact fun e => cone_pos p (bot_unique (le_top.trans e.le))
  · exact fun _ h => ordinary_union_full room h
  exact fun _ _ h => (small_wide fairLaw).cut_union (small_enough fairLaw) h

theorem set_indexed : IndexedSeparation SetAlgebra (Set ℕ) :=
  (indexed_before_coding.rename (codedCompletion fairLaw SetOrder)).reindex Equiv.ulift.symm

theorem set_proper : (⊤ : SetAlgebra) ≠ ⊥ := set_indexed.proper

theorem set_forcing_exists : ∃ (P : Type) (r : Preorder P),
    IndexedSeparation (@Completion P r) (Set ℕ) :=
  ⟨SetForcing,inferInstance,set_indexed⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
