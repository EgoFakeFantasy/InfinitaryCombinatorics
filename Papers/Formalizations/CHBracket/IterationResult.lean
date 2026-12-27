import Formalizations.CHBracket.TwoModel
import Formalizations.CHBracket.IterationIso
import Formalizations.CHBracket.MoveColor

/-!
# The measurable-cardinal theorem for the named iteration

The same bound holds for every presentation of the specified
countable support recursion. The object-level formula refers to
the actual checked ordinals, and the second clause treats all names
for finite colourings before passing to any Boolean point.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical
variable {κ : Cardinal.{0}}

def IterationConclusion (κ : Cardinal.{0}) (A : Type) [CompleteBooleanAlgebra A] : Prop :=
  Nontrivial A ∧ exactValue A κ = ⊤ ∧
  (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) A C) ∧
  sentence A fullCountermodel = ⊤

theorem along {A C : Type} [CompleteBooleanAlgebra A] [Nontrivial A]
    [CompleteBooleanAlgebra C] (e : A ≃o C) (actual : exactValue A κ = ⊤)
    (two : ∀ Y : Type, Finite Y → Nonempty Y → BooleanTwo (Stage κ) A Y) :
    IterationConclusion κ C := by
  have w : exactValue C κ = ⊤ :=
    (move_exact e κ).symm.trans ((congrArg e actual).trans (map_top e))
  exact ⟨e.injective.nontrivial,w,fun _ a b => moveTwo e (two _ a b),exact_full w⟩

variable [OrderBot (Stage κ)]

theorem iteration_result (m : MeasureAt κ) (T : System.{0} (WithTop (Stage κ)))
    (h : CS.Iterates T (@Chip (Stage κ) _)) : IterationConclusion κ (T.BA ⊤) := by
  obtain ⟨e⟩ := CS.fullIso h
  have := m.hasHulls
  exact along e (exact_truth m.hull) (fun _ _ _ => m.two)

theorem iteration_exists (m : MeasureAt κ) :
    ∃ T : System.{0} (WithTop (Stage κ)), CS.Iterates T (@Chip (Stage κ) _) ∧
      IterationConclusion κ (T.BA ⊤) :=
  ⟨system _,CS.charts _,iteration_result m _ (CS.charts _)⟩

theorem ramsey_iteration (m : IsStronglyRamsey κ) (T : System.{0} (WithTop (Stage κ)))
    (h : CS.Iterates T (@Chip (Stage κ) _)) : IterationConclusion κ (T.BA ⊤) := by
  obtain ⟨e⟩ := CS.fullIso h
  have := m.hasHulls
  obtain ⟨M⟩ := m.hasHulls.witness
  exact along e (exact_truth M) (fun _ _ _ => M.two)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
