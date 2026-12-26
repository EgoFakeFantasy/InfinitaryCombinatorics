import Formalizations.CHBracket.Residues
import Formalizations.CHBracket.ObjectCardinal

/-!
# The measurable-cardinal countermodel

All subsets and all colours in the object sentence range over the
Boolean model. The large cardinal hypothesis lives in the ambient
Lean universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

theorem iteration_truth {κ : Cardinal.{0}} [OrderBot (Stage κ)] (M : MeasureAt κ) :
    sentence (B κ) missing = ⊤ :=
  missing_top M.large (iteration_continuum M) (iteration_next M) M.bracket

/-- ZFC with continuum ℵ₂ and no countable full-spectrum colouring. -/
theorem measurable_consistent {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) := by
  obtain ⟨M⟩ := h
  let := M.botStructure
  exact iteration_consistent_of_bracket M M.bracket

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
